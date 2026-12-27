module

public import CompPoly.Data.Bytes.Bias
public import PQZcash.Hash.Blake2s
public import PQZcash.Oracle.Comp

@[expose] public section

/-!
# BLAKE2s as independent oracles

`zakura-core/common` switched Hinoki from BLAKE3 to the BLAKE2s suite
(`crates/hinoki/src/suite.rs`, `crates/hinoki/src/transcript/mod.rs`, and
`crates/hinoki/src/pcs/commitment.rs`):
* `transcript`: BLAKE2s-256 with personalization `"HinokiS1"`, absorbing
  `u64le(len label) ‖ label ‖ input`, covering all seven transcript and
  proof-of-work contexts.
* `merkleLeaf`: BLAKE2s-256 with personalization `"HinokiL1"` (tests only).
* `merkleSaltedLeaf`: BLAKE2s-256 with personalization `"HinokiA1"`.
* `merkleNode`: BLAKE2s-256 with personalization `"HinokiN1"`.
* `bindingWeights`: keyed BLAKE2Xs (unknown output length) on label
  `"Hinoki/S1/binary-weights"`, indexed by 32-byte block.

This module mirrors `PQZcash/Hinoki/Blake3.lean` so the verifier stack and
`fv-hinoki-zk` share one concrete, domain-separated oracle specification and
executable evaluator (`blake2sTables`).
-/

namespace PQZcash.Hinoki.Blake2sSuite

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- A 32-byte BLAKE2s-256 digest (and one BLAKE2Xs output block). -/
abbrev Digest := Vector UInt8 32

/-- The contexts of Hinoki's transcripts and proofs of work. -/
inductive Context
  /-- Circuit transcript (`Blake2sTranscript::new`). -/
  | circuitProof
  /-- fp64 reduction transcript (`FP64_REDUCTION_DOMAIN`). -/
  | fp64Reduction
  /-- Ring-switch transcript. -/
  | ringSwitch
  /-- BEEP opening transcript. -/
  | opening
  /-- Witness-binding transcript. -/
  | witnessBinding
  /-- Circuit proof-of-work domain (`SUMCHECK_WORK_DOMAIN`). -/
  | circuitWork
  /-- Opening proof-of-work domain (`WORK_DOMAIN`). -/
  | openingWork
  deriving DecidableEq

/-- The exact context/domain strings in `zakura-core/common` `main`. -/
def Context.string : Context → String
  | circuitProof => "Halo2 BitZ circuit proof v1"
  | fp64Reduction => "Halo2 BitZ Akita reduction v1"
  | ringSwitch => "Halo2 BitZ ring switch v1"
  | opening => "Halo2 BEEP opening v1"
  | witnessBinding => "Halo2 BEEP witness binding v1"
  | circuitWork => "zcash/halo2-blake2s-bitz/work/v1"
  | openingWork => "Halo2 BitZ opening proof of work v1"

/-- The five independent BLAKE2s uses modeled as separate random oracles. -/
inductive Blake2sOracle
  /-- Labelled transcript and proof-of-work digests (`HinokiS1`). -/
  | transcript
  /-- Unsalted Merkle leaves (`HinokiL1`, tests only). -/
  | merkleLeaf
  /-- Salted Merkle leaves (`HinokiA1`). -/
  | merkleSaltedLeaf
  /-- Merkle inner nodes (`HinokiN1`). -/
  | merkleNode
  /-- Keyed BLAKE2Xs stream for separated binary-binding weights. -/
  | bindingWeights
  deriving DecidableEq

instance : Fintype Blake2sOracle where
  elems := {.transcript, .merkleLeaf, .merkleSaltedLeaf, .merkleNode, .bindingWeights}
  complete i := by cases i <;> decide

/-- Oracle specification for Hinoki's BLAKE2s suite. -/
def blake2s : OracleSpec Blake2sOracle where
  domain
    | .transcript => Context × List UInt8
    | .merkleLeaf | .merkleSaltedLeaf | .merkleNode => List UInt8
    | .bindingWeights => Digest × ℕ
  range
    | .transcript | .merkleLeaf | .merkleSaltedLeaf | .merkleNode | .bindingWeights => Digest

instance : ∀ i, DecidableEq (blake2s.domain i)
  | .transcript => inferInstanceAs (DecidableEq (Context × List UInt8))
  | .merkleLeaf | .merkleSaltedLeaf | .merkleNode => inferInstanceAs (DecidableEq (List UInt8))
  | .bindingWeights => inferInstanceAs (DecidableEq (Digest × ℕ))

instance : ∀ i, DecidableEq (blake2s.range i)
  | .transcript | .merkleLeaf | .merkleSaltedLeaf | .merkleNode | .bindingWeights =>
    inferInstanceAs (DecidableEq Digest)

instance : ∀ i, Fintype (blake2s.range i)
  | .transcript | .merkleLeaf | .merkleSaltedLeaf | .merkleNode | .bindingWeights =>
    inferInstanceAs (Fintype Digest)

instance : ∀ i, Nonempty (blake2s.range i)
  | .transcript | .merkleLeaf | .merkleSaltedLeaf | .merkleNode | .bindingWeights =>
    inferInstanceAs (Nonempty Digest)

/-- Concrete BLAKE2s / BLAKE2Xs call descriptor separating every oracle query. -/
inductive Blake2sCall
  /-- `suite::domain(label)` applied to `input` (personalization `HinokiS1`). -/
  | suite (label : String) (input : List UInt8)
  /-- Merkle digest with personalization `personal` (`HinokiL1`, `HinokiA1`, `HinokiN1`). -/
  | merkle (personal : String) (input : List UInt8)
  /-- Block `index` of keyed BLAKE2Xs on `"Hinoki/S1/binary-weights"`. -/
  | bindingWeights (seed : Digest) (index : ℕ)
  deriving DecidableEq

/-- Map each abstract oracle query to its concrete BLAKE2s call descriptor. -/
def blake2sInput : blake2s.Query → Blake2sCall
  | ⟨.transcript, (context, input)⟩ => .suite context.string input
  | ⟨.merkleLeaf, input⟩ => .merkle "HinokiL1" input
  | ⟨.merkleSaltedLeaf, input⟩ => .merkle "HinokiA1" input
  | ⟨.merkleNode, input⟩ => .merkle "HinokiN1" input
  | ⟨.bindingWeights, (seed, index)⟩ => .bindingWeights seed index

/-- Every oracle query maps to a distinct BLAKE2s call (domain separation). -/
theorem blake2sInput_injective : Function.Injective blake2sInput := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  cases i <;> cases j
  · obtain ⟨c, x⟩ := x
    obtain ⟨c', y⟩ := y
    simp only [blake2sInput, Blake2sCall.suite.injEq] at h
    obtain ⟨hc, rfl⟩ := h
    have : c = c' := by cases c <;> cases c' <;> first | rfl | simp [Context.string] at hc
    rw [this]
  · obtain ⟨c, x⟩ := x; simp [blake2sInput] at h
  · obtain ⟨c, x⟩ := x; simp [blake2sInput] at h
  · obtain ⟨c, x⟩ := x; simp [blake2sInput] at h
  · obtain ⟨c, x⟩ := x; obtain ⟨s, b⟩ := y; simp [blake2sInput] at h
  · obtain ⟨c, y⟩ := y; simp [blake2sInput] at h
  · cases h; rfl
  · injection h with hs; exact absurd hs (by decide)
  · injection h with hs; exact absurd hs (by decide)
  · obtain ⟨s, b⟩ := y; simp [blake2sInput] at h
  · obtain ⟨c, y⟩ := y; simp [blake2sInput] at h
  · injection h with hs; exact absurd hs (by decide)
  · cases h; rfl
  · injection h with hs; exact absurd hs (by decide)
  · obtain ⟨s, b⟩ := y; simp [blake2sInput] at h
  · obtain ⟨c, y⟩ := y; simp [blake2sInput] at h
  · injection h with hs; exact absurd hs (by decide)
  · injection h with hs; exact absurd hs (by decide)
  · cases h; rfl
  · obtain ⟨s, b⟩ := y; simp [blake2sInput] at h
  · obtain ⟨s, b⟩ := x; obtain ⟨c, y⟩ := y; simp [blake2sInput] at h
  · obtain ⟨s, b⟩ := x; simp [blake2sInput] at h
  · obtain ⟨s, b⟩ := x; simp [blake2sInput] at h
  · obtain ⟨s, b⟩ := x; simp [blake2sInput] at h
  · obtain ⟨s, b⟩ := x
    obtain ⟨s', b'⟩ := y
    simp only [blake2sInput, Blake2sCall.bindingWeights.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- Evaluate a single BLAKE2s query concretely using `PQZcash.Hash.Blake2s`. -/
def blake2sDigest (query : blake2s.Query) : Digest :=
  match blake2sInput query with
  | .suite label input => Hash.Blake2s.suiteDomain label input
  | .merkle personal input => Hash.Blake2s.hash personal.toUTF8.toList input
  | .bindingWeights seed index =>
    let root := Hash.Blake2s.xofRoot seed.toList "Hinoki/S1/binary-weights".toUTF8.toList
    Hash.Blake2s.xofBlock root (UInt32.ofNat index)

/-- Executable oracle table backed by `PQZcash.Hash.Blake2s`. -/
def blake2sTables : blake2s.Tables := fun i =>
  match i with
  | .transcript => fun asked => blake2sDigest ⟨.transcript, asked⟩
  | .merkleLeaf => fun input => blake2sDigest ⟨.merkleLeaf, input⟩
  | .merkleSaltedLeaf => fun input => blake2sDigest ⟨.merkleSaltedLeaf, input⟩
  | .merkleNode => fun input => blake2sDigest ⟨.merkleNode, input⟩
  | .bindingWeights => fun asked => blake2sDigest ⟨.bindingWeights, asked⟩

end PQZcash.Hinoki.Blake2sSuite
