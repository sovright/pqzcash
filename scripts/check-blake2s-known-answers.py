#!/usr/bin/env python3
"""Independently cross-check PQZcash/Hash/Blake2s.lean known answers without Lean.

Implements RFC 7693 BLAKE2s-256 and BLAKE2Xs (unknown output length, 0xFFFF)
directly from the specification and verifies every `example` in the
`Known answers` section of `PQZcash/Hash/Blake2s.lean`.
"""

import hashlib
import pathlib
import re
import struct
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN = ROOT / "PQZcash" / "Hash" / "Blake2s.lean"

MASK = 0xFFFFFFFF
IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
SIGMA = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
]


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & MASK


def g(v, a, b, c, d, x, y):
    v[a] = (v[a] + v[b] + x) & MASK
    v[d] = rotr(v[d] ^ v[a], 16)
    v[c] = (v[c] + v[d]) & MASK
    v[b] = rotr(v[b] ^ v[c], 12)
    v[a] = (v[a] + v[b] + y) & MASK
    v[d] = rotr(v[d] ^ v[a], 8)
    v[c] = (v[c] + v[d]) & MASK
    v[b] = rotr(v[b] ^ v[c], 7)


def blake2s(
    data: bytes,
    key: bytes = b"",
    digest_len: int = 32,
    fanout: int = 1,
    max_depth: int = 1,
    leaf_length: int = 0,
    node_offset: int = 0,
    node_depth: int = 0,
    inner_len: int = 0,
    personal: bytes = b"",
) -> bytes:
    assert len(key) <= 32
    assert len(personal) <= 8
    pers = personal.ljust(8, b"\x00")
    p = [
        digest_len | (len(key) << 8) | (fanout << 16) | (max_depth << 24),
        leaf_length & MASK,
        node_offset & MASK,
        ((node_offset >> 32) & 0xFFFF) | (node_depth << 16) | (inner_len << 24),
        0,
        0,
        struct.unpack("<I", pers[:4])[0],
        struct.unpack("<I", pers[4:8])[0],
    ]
    h = [IV[i] ^ p[i] for i in range(8)]
    buf = (key.ljust(64, b"\x00") if key else b"") + data
    if not buf:
        buf = b"\x00"
        real_len = 0
    else:
        real_len = len(buf)
    blocks = max(1, (len(buf) + 63) // 64)
    for bi in range(blocks):
        chunk = buf[bi * 64 : (bi + 1) * 64]
        last = bi == blocks - 1
        t = real_len if last else (bi + 1) * 64
        m = list(struct.unpack("<16I", chunk.ljust(64, b"\x00")))
        v = h + IV[:4] + [
            IV[4] ^ (t & MASK),
            IV[5] ^ ((t >> 32) & MASK),
            IV[6] ^ (MASK if last else 0),
            IV[7],
        ]
        for r in range(10):
            s = SIGMA[r]
            g(v, 0, 4, 8, 12, m[s[0]], m[s[1]])
            g(v, 1, 5, 9, 13, m[s[2]], m[s[3]])
            g(v, 2, 6, 10, 14, m[s[4]], m[s[5]])
            g(v, 3, 7, 11, 15, m[s[6]], m[s[7]])
            g(v, 0, 5, 10, 15, m[s[8]], m[s[9]])
            g(v, 1, 6, 11, 12, m[s[10]], m[s[11]])
            g(v, 2, 7, 8, 13, m[s[12]], m[s[13]])
            g(v, 3, 4, 9, 14, m[s[14]], m[s[15]])
        h = [h[i] ^ v[i] ^ v[i + 8] for i in range(8)]
    return struct.pack("<8I", *h)[:digest_len]


def blake2xs(key: bytes, message: bytes, length: int) -> bytes:
    unknown = 0xFFFF << 32
    root = blake2s(message, key=key, node_offset=unknown)
    out = bytearray()
    idx = 0
    while len(out) < length:
        out.extend(
            blake2s(
                root,
                digest_len=32,
                fanout=0,
                max_depth=0,
                leaf_length=32,
                node_offset=unknown | idx,
                inner_len=32,
            )
        )
        idx += 1
    return bytes(out[:length])


def main() -> int:
    text = LEAN.read_text()
    seed = bytes(range(32))

    # Cross-check against Python stdlib hashlib.blake2s too.
    assert blake2s(b"") == hashlib.blake2s(b"").digest()
    assert blake2s(b"abc") == hashlib.blake2s(b"abc").digest()

    checks = [
        ("empty", blake2s(b"").hex()),
        ("abc", blake2s(b"abc").hex()),
        ("salts", blake2xs(seed, b"Hinoki/S1/row-salts", 64).hex()),
        ("masks", blake2xs(seed, b"Hinoki/S1/field-masks", 64).hex()),
        ("weights", blake2xs(seed, b"Hinoki/S1/binary-weights", 64).hex()),
    ]
    # Parse every example's RHS byte list (`[0x.., ...]`).
    rhs_blocks = re.findall(r'=\s*\[([0-9a-fx,\s]+)\]\s*:=', text)
    found = ["".join(f"{int(b, 16):02x}" for b in re.findall(r'0x([0-9a-fA-F]{2})', blk)) for blk in rhs_blocks]
    expected = [hex_val for _, hex_val in checks]
    if found != expected:
        print("MISMATCH between Lean known answers and Python RFC 7693/BLAKE2Xs:")
        for (name, exp), got in zip(checks, found):
            if exp != got:
                print(f"  {name}: expected {exp}, got {got}")
        return 1
    print(f"OK: verified {len(checks)} BLAKE2s/BLAKE2Xs known answers against RFC 7693.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
