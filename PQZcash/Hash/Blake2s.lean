module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# BLAKE2s and BLAKE2Xs

An executable BLAKE2s-256 (RFC 7693) and BLAKE2Xs unknown-output-length XOF
(BLAKE2X specification, Sections 2 and 3) on lists of bytes, with `UInt32` for
its 32-bit words.

Hinoki switched from BLAKE3 to the BLAKE2s suite in `zakura-core/common`:
* Labelled digests (`suite::domain`): BLAKE2s-256 with personalization `HinokiS1`,
  absorbing `u64le(len label) ‖ label ‖ message`.
* Transcript/mixer expansion (`suite::expand`): unkeyed BLAKE2Xs with unknown
  output length (`0xFFFF`) applied to the 32-byte digest of the state.
* Keyed streams (`suite::salts`, `suite::masks`, `suite::weights`): keyed
  BLAKE2Xs with unknown output length on `Hinoki/S1/{row-salts,field-masks,binary-weights}`.
* Merkle trees (`pcs/commitment.rs`): BLAKE2s-256 with personalizations
  `HinokiN1` (inner nodes), `HinokiL1` (unsalted test leaves), and `HinokiA1`
  (salted leaves).

Every definition is a total function by structural recursion on lists, numbers
and fixed-length vectors, with no `IO`, `extern` or `implemented_by`, so the
Lean kernel and compiled code evaluate the same definitions.
-/

namespace PQZcash.Hash.Blake2s

/-! ## Words and bytes -/

/-- Replace entry `i` of a vector. -/
def upd {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) (x : α) : Vector α n :=
  v.set i.val x i.isLt

/-- Read a 32-bit little-endian word from the first 4 bytes (missing bytes read as 0). -/
def wordLE (bytes : List UInt8) : UInt32 :=
  (bytes.take 4).reverse.foldl (fun word byte => (word <<< 8) ||| byte.toUInt32) 0

/-- Read the first 64 bytes as 16 little-endian words, zero-padded if short. -/
def loadBlock (bytes : List UInt8) : Vector UInt32 16 :=
  Vector.ofFn fun i : Fin 16 => wordLE (bytes.drop (4 * i.val))

/-- Convert 8 words to 32 bytes, little-endian. -/
def words32Bytes (words : Vector UInt32 8) : Vector UInt8 32 :=
  Vector.ofFn fun i : Fin 32 =>
    (words.get ⟨i.val / 4, by omega⟩ >>> UInt32.ofNat (8 * (i.val % 4))).toUInt8

/-- Encode a 64-byte block from a shorter key, zero-padded on the right. -/
def padKeyBlock (key : List UInt8) : Vector UInt32 16 :=
  loadBlock (key.take 32)

/-! ## Constants (RFC 7693 Section 2.1, 2.7) -/

/-- The BLAKE2s initial value (identical to SHA-256 IV). -/
def IV : Vector UInt32 8 :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- The 10-round message schedule permutation `SIGMA` (RFC 7693 Section 2.7). -/
def sigma : Vector (Vector (Fin 16) 16) 10 :=
  #v[
    #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    #v[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    #v[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    #v[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    #v[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    #v[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    #v[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    #v[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    #v[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    #v[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]
  ]

/-! ## Parameters (RFC 7693 Section 2.5) -/

/-- Parameters for a 32-byte BLAKE2s hash call. -/
structure Params where
  /-- Output digest length in bytes (`1..=32`, default `32`). -/
  digestLen : UInt8 := 32
  /-- Fanout (`1` for sequential mode, `0` for BLAKE2Xs output blocks). -/
  fanout : UInt8 := 1
  /-- Maximal depth (`1` for sequential mode, `0` for BLAKE2Xs output blocks). -/
  maxDepth : UInt8 := 1
  /-- Maximal leaf byte length (`0` for sequential mode, `32` for BLAKE2Xs output blocks). -/
  leafLength : UInt32 := 0
  /-- 48-bit node offset (high 16 bits hold XOF length `0xFFFF` for unknown-length BLAKE2Xs). -/
  nodeOffset : UInt64 := 0
  /-- Node depth (`0` for sequential mode and BLAKE2Xs). -/
  nodeDepth : UInt8 := 0
  /-- Inner digest length (`0` for sequential mode, `32` for BLAKE2Xs output blocks). -/
  innerLen : UInt8 := 0
  /-- 8-byte personalization string (zero-padded if shorter). -/
  personal : List UInt8 := []

/-- Build the 8-word parameter block XORed into `IV` to initialize the chaining state. -/
def initState (p : Params) (keyLen : UInt8) : Vector UInt32 8 :=
  let w0 : UInt32 :=
    p.digestLen.toUInt32
      ||| (keyLen.toUInt32 <<< 8)
      ||| (p.fanout.toUInt32 <<< 16)
      ||| (p.maxDepth.toUInt32 <<< 24)
  let w1 : UInt32 := p.leafLength
  let w2 : UInt32 := (p.nodeOffset &&& 0xffffffff).toUInt32
  let w3 : UInt32 :=
    (((p.nodeOffset >>> 32) &&& 0xffff).toUInt32)
      ||| (p.nodeDepth.toUInt32 <<< 16)
      ||| (p.innerLen.toUInt32 <<< 24)
  let w6 : UInt32 := wordLE (p.personal.take 4)
  let w7 : UInt32 := wordLE ((p.personal.drop 4).take 4)
  let param : Vector UInt32 8 := #v[w0, w1, w2, w3, 0, 0, w6, w7]
  Vector.ofFn fun i : Fin 8 => IV.get i ^^^ param.get i

/-! ## Compression (RFC 7693 Section 3.1–3.2) -/

/-- Rotate a 32-bit word right by `n` bits (`1 ≤ n ≤ 31`). -/
def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The BLAKE2s mixing function `G` (RFC 7693 Section 3.1). -/
def mix (v : Vector UInt32 16) (a b c d : Fin 16) (x y : UInt32) : Vector UInt32 16 :=
  let va := v.get a + v.get b + x
  let vd := rotr (v.get d ^^^ va) 16
  let vc := v.get c + vd
  let vb := rotr (v.get b ^^^ vc) 12
  let va := va + vb + y
  let vd := rotr (vd ^^^ va) 8
  let vc := vc + vd
  let vb := rotr (vb ^^^ vc) 7
  upd (upd (upd (upd v a va) b vb) c vc) d vd

/-- One round of BLAKE2s using schedule row `s`. -/
def round (v : Vector UInt32 16) (m : Vector UInt32 16) (s : Vector (Fin 16) 16) :
    Vector UInt32 16 :=
  let v := mix v 0 4 8 12 (m.get (s.get 0)) (m.get (s.get 1))
  let v := mix v 1 5 9 13 (m.get (s.get 2)) (m.get (s.get 3))
  let v := mix v 2 6 10 14 (m.get (s.get 4)) (m.get (s.get 5))
  let v := mix v 3 7 11 15 (m.get (s.get 6)) (m.get (s.get 7))
  let v := mix v 0 5 10 15 (m.get (s.get 8)) (m.get (s.get 9))
  let v := mix v 1 6 11 12 (m.get (s.get 10)) (m.get (s.get 11))
  let v := mix v 2 7 8 13 (m.get (s.get 12)) (m.get (s.get 13))
  mix v 3 4 9 14 (m.get (s.get 14)) (m.get (s.get 15))

/-- The BLAKE2s compression function `F` (RFC 7693 Section 3.2). -/
def compress (h : Vector UInt32 8) (m : Vector UInt32 16) (t : UInt64) (last : Bool) :
    Vector UInt32 8 :=
  let tLo : UInt32 := (t &&& 0xffffffff).toUInt32
  let tHi : UInt32 := (t >>> 32).toUInt32
  let f0 : UInt32 := if last then 0xffffffff else 0
  let v0 : Vector UInt32 16 :=
    #v[h.get 0, h.get 1, h.get 2, h.get 3,
       h.get 4, h.get 5, h.get 6, h.get 7,
       IV.get 0, IV.get 1, IV.get 2, IV.get 3,
       IV.get 4 ^^^ tLo, IV.get 5 ^^^ tHi, IV.get 6 ^^^ f0, IV.get 7]
  let v := (List.finRange 10).foldl (fun st r => round st m (sigma.get r)) v0
  Vector.ofFn fun i : Fin 8 =>
    h.get i ^^^ v.get ⟨i.val, by omega⟩ ^^^ v.get ⟨i.val + 8, by omega⟩

/-! ## Streaming and one-shot hashing -/

/-- Compress full 64-byte blocks followed by the final block. `more` counts non-final blocks. -/
def hashBlocks : ℕ → Vector UInt32 8 → UInt64 → List UInt8 → Vector UInt32 8
  | 0, h, t, bytes =>
    compress h (loadBlock bytes) (t + UInt64.ofNat bytes.length) true
  | more + 1, h, t, bytes =>
    let t' := t + 64
    let h' := compress h (loadBlock bytes) t' false
    hashBlocks more h' t' (bytes.drop 64)

/-- Compute a 32-byte BLAKE2s digest with parameters `p` and optional `key` (≤ 32 bytes). -/
def hashWith (p : Params) (key : List UInt8) (input : List UInt8) : Vector UInt8 32 :=
  let k := key.take 32
  let h0 := initState p (UInt8.ofNat k.length)
  let hFinal :=
    if k.isEmpty then
      hashBlocks ((input.length - 1) / 64) h0 0 input
    else if input.isEmpty then
      compress h0 (padKeyBlock k) 64 true
    else
      let h1 := compress h0 (padKeyBlock k) 64 false
      hashBlocks ((input.length - 1) / 64) h1 64 input
  words32Bytes hFinal

/-- Unkeyed BLAKE2s-256 with optional 8-byte personalization. -/
def hash (personal : List UInt8 := []) (input : List UInt8) : Vector UInt8 32 :=
  hashWith { personal } [] input

/-- Keyed BLAKE2s-256 (optional personalization). -/
def hashKeyed (key : List UInt8) (personal : List UInt8 := []) (input : List UInt8) :
    Vector UInt8 32 :=
  hashWith { personal } key input

/-! ## BLAKE2Xs unknown-output-length XOF (BLAKE2X Sections 2 and 3) -/

/-- The high 16-bit marker stored in `nodeOffset` for unknown-length BLAKE2Xs. -/
def unknownXofOffset : UInt64 := (0xffff : UInt64) <<< 32

/-- Parameters of the BLAKE2Xs output block at 32-bit block index `index`. -/
def xofBlockParams (index : UInt32) : Params :=
  { digestLen := 32
    fanout := 0
    maxDepth := 0
    leafLength := 32
    nodeOffset := unknownXofOffset ||| index.toUInt64
    nodeDepth := 0
    innerLen := 32 }

/-- The 32-byte BLAKE2Xs root hash for an unknown-length stream. -/
def xofRoot (key : List UInt8) (message : List UInt8) : Vector UInt8 32 :=
  hashWith { nodeOffset := unknownXofOffset } key message

/-- Output block `index` (32 bytes) derived from a BLAKE2Xs root hash. -/
def xofBlock (root : Vector UInt8 32) (index : UInt32) : Vector UInt8 32 :=
  hashWith (xofBlockParams index) [] root.toList

/-- Concatenate the first `count` 32-byte output blocks of a BLAKE2Xs stream starting at `start`. -/
def xofBlocksFrom (root : Vector UInt8 32) (start : UInt32) : ℕ → List UInt8
  | 0 => []
  | n + 1 => (xofBlock root start).toList ++ xofBlocksFrom root (start + 1) n

/-- First `length` bytes of the BLAKE2Xs unknown-length stream for `(key, message)`. -/
def xof (key : List UInt8) (message : List UInt8) (length : ℕ) : List UInt8 :=
  let root := xofRoot key message
  let blocks := (length + 31) / 32
  (xofBlocksFrom root 0 blocks).take length

/-! ## Hinoki suite helpers (`crates/hinoki/src/suite.rs`) -/

/-- Personalization byte list for Hinoki labelled digests and transcripts. -/
def hinokiSuitePersonal : List UInt8 := [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x53, 0x31]

/-- Personalization byte list for Hinoki Merkle inner nodes. -/
def hinokiNodePersonal : List UInt8 := [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x4e, 0x31]

/-- Personalization byte list for Hinoki unsalted Merkle leaves (tests only). -/
def hinokiLeafPersonal : List UInt8 := [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x4c, 0x31]

/-- Personalization byte list for Hinoki salted Merkle leaves. -/
def hinokiSaltedLeafPersonal : List UInt8 := [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x41, 0x31]

/-- Encode a natural number as 8 little-endian bytes (`u64::to_le_bytes`). -/
def encodeU64LE (n : ℕ) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)

/-- Hinoki `suite::domain(label)` applied to `message`, with `label` already UTF-8 encoded. -/
def suiteDomainBytes (label : List UInt8) (message : List UInt8) : Vector UInt8 32 :=
  hash hinokiSuitePersonal (encodeU64LE label.length ++ label ++ message)

/-- Hinoki `suite::domain(label)` applied to `message`. -/
def suiteDomain (label : String) (message : List UInt8) : Vector UInt8 32 :=
  suiteDomainBytes label.toUTF8.toList message

/-- Hinoki `suite::expand(&state)` reading `length` bytes from the state's digest. -/
def suiteExpand (digest : Vector UInt8 32) (length : ℕ) : List UInt8 :=
  xof [] digest.toList length

/-- Encode a lowercase hex string into bytes for known-answer checks. -/
def hexDigit (c : Char) : UInt8 :=
  if '0' ≤ c && c ≤ '9' then UInt8.ofNat (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then UInt8.ofNat (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then UInt8.ofNat (10 + c.toNat - 'A'.toNat)
  else 0

def unhexChars : List Char → List UInt8
  | a :: b :: rest => ((hexDigit a <<< 4) ||| hexDigit b) :: unhexChars rest
  | _ => []

def hexBytes (s : String) : List UInt8 := unhexChars s.toList

/-! ## Known answers -/

-- RFC 7693 BLAKE2s-256 of empty input `""`.
example : (hash [] []).toList =
    [0x69, 0x21, 0x7a, 0x30, 0x79, 0x90, 0x80, 0x94, 0xe1, 0x11, 0x21, 0xd0,
     0x42, 0x35, 0x4a, 0x7c, 0x1f, 0x55, 0xb6, 0x48, 0x2c, 0xa1, 0xa5, 0x1e,
     0x1b, 0x25, 0x0d, 0xfd, 0x1e, 0xd0, 0xee, 0xf9] := by
  decide +kernel

-- RFC 7693 BLAKE2s-256 of `"abc"`.
example : (hash [] [0x61, 0x62, 0x63]).toList =
    [0x50, 0x8c, 0x5e, 0x8c, 0x32, 0x7c, 0x14, 0xe2, 0xe1, 0xa7, 0x2b, 0xa3,
     0x4e, 0xeb, 0x45, 0x2f, 0x37, 0x45, 0x8b, 0x20, 0x9e, 0xd6, 0x3a, 0x29,
     0x4d, 0x99, 0x9b, 0x4c, 0x86, 0x67, 0x59, 0x82] := by
  decide +kernel

-- Keyed BLAKE2Xs unknown-length vectors from `crates/hinoki/src/suite.rs`
-- (Go `x/crypto/blake2s.NewXOF(OutputLengthUnknown, 00..1f)`).
def suiteTestSeed : List UInt8 := (List.range 32).map UInt8.ofNat

example : xof suiteTestSeed [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x2f, 0x53, 0x31, 0x2f, 0x72, 0x6f,
     0x77, 0x2d, 0x73, 0x61, 0x6c, 0x74, 0x73] 64 =
    [0x24, 0x1d, 0x7c, 0x6e, 0x9b, 0xd9, 0x87, 0x1f, 0x99, 0x14, 0x50, 0x0c,
     0x9b, 0x8a, 0xa7, 0xe6, 0x63, 0x63, 0xf6, 0x5d, 0x5b, 0x1e, 0x6f, 0xac,
     0x61, 0x25, 0x0c, 0x12, 0x44, 0x97, 0x2e, 0xc4, 0x1d, 0xf3, 0x66, 0xa8,
     0xd6, 0x5d, 0xb4, 0x4d, 0xb0, 0xc3, 0xe6, 0x1b, 0x28, 0xa8, 0xe0, 0x35,
     0xcb, 0x17, 0x69, 0x27, 0xb5, 0x30, 0x47, 0x94, 0x7c, 0x8d, 0x69, 0x11,
     0xee, 0x4f, 0x73, 0x50] := by
  decide +kernel

example : xof suiteTestSeed [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x2f, 0x53, 0x31, 0x2f, 0x66, 0x69,
     0x65, 0x6c, 0x64, 0x2d, 0x6d, 0x61, 0x73, 0x6b, 0x73] 64 =
    [0x10, 0x0a, 0x7d, 0x62, 0x6e, 0x59, 0x71, 0x7e, 0xbd, 0x02, 0x49, 0xe3,
     0x9f, 0x20, 0x5c, 0xed, 0x21, 0x58, 0x5c, 0x7f, 0xce, 0xce, 0x88, 0x93,
     0x57, 0x57, 0x8a, 0x7c, 0xc2, 0xa7, 0xf3, 0xd7, 0xa7, 0xba, 0x18, 0x1f,
     0xf9, 0xa1, 0xf6, 0x46, 0x28, 0xf4, 0xe4, 0x8d, 0xa8, 0x6a, 0x3f, 0xc1,
     0xdd, 0xf5, 0x91, 0x67, 0xd9, 0x0b, 0xf8, 0x17, 0x5a, 0x4d, 0x99, 0x95,
     0xb9, 0x25, 0x6a, 0x9e] := by
  decide +kernel

example : xof suiteTestSeed [0x48, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x2f, 0x53, 0x31, 0x2f, 0x62, 0x69,
     0x6e, 0x61, 0x72, 0x79, 0x2d, 0x77, 0x65, 0x69, 0x67, 0x68, 0x74, 0x73] 64 =
    [0xd6, 0xe5, 0x38, 0xee, 0xc6, 0x9a, 0xb4, 0x71, 0x5f, 0x11, 0x1c, 0x3f,
     0xda, 0xb7, 0x18, 0xa9, 0x4f, 0xe4, 0x8d, 0xed, 0xab, 0x3d, 0xd8, 0xfa,
     0x33, 0x9c, 0xaf, 0x66, 0xe1, 0x95, 0x30, 0xac, 0x7a, 0xed, 0xf6, 0x0b,
     0xa2, 0x8a, 0xea, 0xe4, 0x15, 0x1d, 0x85, 0xce, 0x7e, 0xb2, 0x6a, 0x1b,
     0x9c, 0xcd, 0x7b, 0x0a, 0xca, 0x2e, 0x85, 0x40, 0x50, 0x24, 0x70, 0x0e,
     0x42, 0x33, 0xc3, 0x93] := by
  decide +kernel

end PQZcash.Hash.Blake2s
