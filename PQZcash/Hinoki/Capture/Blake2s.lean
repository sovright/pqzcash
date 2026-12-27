module

public import PQZcash.Hinoki.Blake2s
public import PQZcash.Hash.Blake2s

@[expose] public section

/-!
# Verifying Hinoki BLAKE2s captures and `key/v2` digests

Mirrors `PQZcash/Hinoki/Capture/Blake3.lean` for `zakura-core/common`'s
current BLAKE2s suite (`zcash/halo2-hinoki/key/v2`, `HinokiS1`, `HinokiN1`,
`HinokiL1`, `HinokiA1`, and BLAKE2Xs).

This file is intentionally decoupled from `PQZcash/Hinoki/Capture/Replay.lean`
so it builds cleanly on top of `fv-blake3` while preserving existing BLAKE3
fixtures until the full verifier stack is ported off BLAKE3.
-/

namespace PQZcash.Hinoki.Blake2sSuite

/-- Parameters of a `zakura-core/common` `zcash/halo2-hinoki/key/v2` digest. -/
structure KeyDigestV2 where
  /-- Application transcript domain bytes. -/
  domain : List UInt8
  /-- 32-byte compiled relation digest. -/
  circuitDigest : List UInt8
  /-- Base-two logarithm of the row count. -/
  logRows : UInt8
  /-- Base-two logarithm of the total witness grid bit count. -/
  logBits : UInt8
  /-- Six-byte BEEP opening frame. -/
  beepFrame : List UInt8
  /-- Number of occupied data words (`Policy::data_words`). -/
  dataWords : ℕ
  /-- Security target in bits (`TARGET = 128`). -/
  target : ℕ := 128
  /-- Field width in bits (`FIELD_BITS = 128`). -/
  fieldBits : ℕ := 128
  /-- Default Johnson slack log (`JOHNSON_SLACK_LOG = 8`). -/
  johnsonSlackLog : UInt32 := 8
  /-- Witness binding sample count (`BINDING_SAMPLES = 2`). -/
  bindingSamples : ℕ := 2
  /-- Per-level explicit Johnson slack logs (default `[8, 8]`). -/
  slackLogs : List UInt8 := [8, 8]
  /-- Sumcheck proof-of-work threshold (`WORK_BITS = 10`). -/
  workBits : UInt32 := 10
  /-- Expected 32-byte BLAKE2s digest. -/
  expected : String

/-- Encode a `UInt32` as 4 little-endian bytes. -/
def encodeU32LE (n : UInt32) : List UInt8 :=
  [ n.toUInt8
  , (n >>> 8).toUInt8
  , (n >>> 16).toUInt8
  , (n >>> 24).toUInt8 ]

/-- Serialize the exact bytes hashed under `zcash/halo2-hinoki/key/v2` in
`crates/hinoki/src/proof/mod.rs` and `crates/hinoki/src/pcs/beep/mod.rs`. -/
def KeyDigestV2.input (k : KeyDigestV2) : List UInt8 :=
  Hash.Blake2s.encodeU64LE k.domain.length
    ++ k.domain
    ++ k.circuitDigest
    ++ [k.logRows, k.logBits]
    ++ k.beepFrame
    ++ Hash.Blake2s.encodeU64LE k.dataWords
    ++ Hash.Blake2s.encodeU64LE k.target
    ++ Hash.Blake2s.encodeU64LE k.fieldBits
    ++ encodeU32LE k.johnsonSlackLog
    ++ Hash.Blake2s.encodeU64LE k.bindingSamples
    ++ k.slackLogs
    ++ encodeU32LE k.workBits

/-- Compute the `zcash/halo2-hinoki/key/v2` digest using BLAKE2s. -/
def KeyDigestV2.compute (k : KeyDigestV2) : Vector UInt8 32 :=
  Hash.Blake2s.suiteDomain "zcash/halo2-hinoki/key/v2" k.input

/-- Check that `k.compute` matches `k.expected`. -/
def KeyDigestV2.matches (k : KeyDigestV2) : Bool :=
  k.compute.toList == Hash.Blake2s.hexBytes k.expected

/-- Check a BLAKE2s proof-of-work hash under `context` (`openingWork` or `circuitWork`). -/
def isWorkHash (context : Context) (input hash : String) : Bool :=
  (blake2sDigest ⟨.transcript, (context, Hash.Blake2s.hexBytes input)⟩).toList
    == Hash.Blake2s.hexBytes hash

/-- Check the start of the compact BEEP mixer stream derived via BLAKE2s + BLAKE2Xs. -/
def isMixerStart (seed start : String) : Bool :=
  let digest := Hash.Blake2s.suiteDomain "Halo2 BEEP compact mixer v1" (Hash.Blake2s.hexBytes seed)
  let expected := Hash.Blake2s.hexBytes start
  Hash.Blake2s.suiteExpand digest expected.length == expected

/-- Check a Merkle inner node hash (`HinokiN1`). -/
def isMerkleNode (left right parent : String) : Bool :=
  (blake2sDigest ⟨.merkleNode, Hash.Blake2s.hexBytes left ++ Hash.Blake2s.hexBytes right⟩).toList
    == Hash.Blake2s.hexBytes parent

/-- Check a salted Merkle leaf hash (`HinokiA1`). -/
def isSaltedLeaf (salt row leaf : String) : Bool :=
  (blake2sDigest ⟨.merkleSaltedLeaf, Hash.Blake2s.hexBytes salt ++ Hash.Blake2s.hexBytes row⟩).toList
    == Hash.Blake2s.hexBytes leaf

/-! ## Cross-check against `zakura-core/common` `main` -/

/-- The pinned `product_gate` key from `zakura-core/common` `main`
(`crates/hinoki/src/proof/tests/known_answers.rs`). -/
def productGateKeyV2 : KeyDigestV2 :=
  { domain := [0x6b, 0x6e, 0x6f, 0x77, 0x6e, 0x20, 0x61, 0x6e, 0x73, 0x77, 0x65, 0x72,
     0x73]
    circuitDigest := [0x0e, 0xfa, 0xca, 0xa4, 0x6b, 0xa5, 0x41, 0x3f, 0x38, 0x21, 0x6b, 0x24,
     0x7e, 0x62, 0x09, 0x1b, 0xf0, 0x47, 0x02, 0x83, 0x74, 0x41, 0x44, 0x5c,
     0xa3, 0xa3, 0xb0, 0x11, 0x20, 0x69, 0x3c, 0xec]
    logRows := 16
    logBits := 20
    beepFrame := [0xed, 0x12, 0x04, 0x76, 0x03, 0x38]
    dataWords := 857
    slackLogs := [14, 10]
    expected := "87f6aa28114113e983b3019cf8b03c4f28e094254143bb44284011268df62799" }

/-- Kernel check: Lean's BLAKE2s `key/v2` digest matches `zakura-core/common`'s
pinned `product_gate` key digest byte-for-byte. -/
theorem productGateKeyV2_matches :
    (Hash.Blake2s.suiteDomainBytes [0x7a, 0x63, 0x61, 0x73, 0x68, 0x2f, 0x68, 0x61, 0x6c, 0x6f, 0x32, 0x2d,
     0x68, 0x69, 0x6e, 0x6f, 0x6b, 0x69, 0x2f, 0x6b, 0x65, 0x79, 0x2f, 0x76,
     0x32] productGateKeyV2.input).toList
      = [0x87, 0xf6, 0xaa, 0x28, 0x11, 0x41, 0x13, 0xe9, 0x83, 0xb3, 0x01, 0x9c,
     0xf8, 0xb0, 0x3c, 0x4f, 0x28, 0xe0, 0x94, 0x25, 0x41, 0x43, 0xbb, 0x44,
     0x28, 0x40, 0x11, 0x26, 0x8d, 0xf6, 0x27, 0x99] := by
  decide +kernel

/-- Kernel check: `suite::domain` and `suite::expand` match the RFC 7693 /
BLAKE2Xs reference outputs. -/
theorem suiteDomain_expand_check :
    let d := Hash.Blake2s.suiteDomainBytes [0x48, 0x61, 0x6c, 0x6f, 0x32, 0x20, 0x42, 0x45, 0x45, 0x50, 0x20, 0x6f,
     0x70, 0x65, 0x6e, 0x69, 0x6e, 0x67, 0x20, 0x76, 0x31] [0x61, 0x62, 0x63]
    d.toList == [0x4d, 0xaa, 0x4e, 0xb5, 0x84, 0xa4, 0x5d, 0xbf, 0xa3, 0xc9, 0xcf, 0xcd,
     0x02, 0xe4, 0x57, 0xf2, 0x50, 0xf6, 0xc5, 0x75, 0x5b, 0x47, 0x47, 0xf7,
     0x7e, 0x8e, 0xd3, 0xce, 0xec, 0x9c, 0x68, 0x63]
    && Hash.Blake2s.suiteExpand d 32 == [0x60, 0x3d, 0xfb, 0x88, 0xd8, 0x50, 0xa1, 0xb2, 0x9c, 0xf5, 0x31, 0xb5,
     0x2c, 0xd7, 0x68, 0x7a, 0x34, 0xb7, 0xe7, 0x53, 0xd7, 0x5b, 0x94, 0xe0,
     0xbf, 0xe5, 0x95, 0xcb, 0x41, 0x36, 0x4b, 0x0c] := by
  decide +kernel

/-- Kernel check: Merkle inner node (`HinokiN1`) and salted leaf (`HinokiA1`). -/
theorem merkle_blake2s_check :
    (Hash.Blake2s.hash Hash.Blake2s.hinokiNodePersonal
      ([0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
     0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
     0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01] ++ [0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02,
     0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02,
     0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02, 0x02])).toList
      == [0x46, 0xd7, 0x33, 0xbc, 0x6b, 0xaa, 0x5c, 0x58, 0xde, 0xaf, 0x7b, 0x86,
     0x76, 0xb3, 0x54, 0x06, 0xcd, 0xa4, 0xd1, 0x9a, 0x9c, 0xa0, 0x5f, 0x90,
     0xa7, 0x4e, 0x10, 0x85, 0xab, 0xce, 0x1e, 0x6b]
    && (Hash.Blake2s.hash Hash.Blake2s.hinokiSaltedLeafPersonal
      ([0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03,
     0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03,
     0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03] ++ [0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04,
     0x04, 0x04, 0x04, 0x04])).toList
      == [0x83, 0x32, 0x63, 0x24, 0xbd, 0x9a, 0x37, 0xd1, 0x61, 0x68, 0x69, 0x45,
     0x46, 0x3d, 0x8b, 0x9c, 0x74, 0xe6, 0x66, 0x30, 0x56, 0x83, 0x5d, 0xe3,
     0x45, 0x7f, 0xc5, 0x09, 0x5d, 0x15, 0x42, 0x90] := by
  decide +kernel

end PQZcash.Hinoki.Blake2sSuite
