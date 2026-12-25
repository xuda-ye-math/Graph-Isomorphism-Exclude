module

public import GITheory.Algebra.Finite.FlagSchedule
public import GIReduce.Algebra.Finite.Refine

@[expose] public section

/-!
# Transport along an invariant flag

The comparison sequence has exactly `(n+1)^2` entries. The orbit cap is
`q^((2d)^2)` where `q` is the supplied field size and `d` the largest
dimension jump. For a complete flag over the prime field this is `p^4`.
The same generator list may specify a proper subgroup of the cover.
-/

namespace GI.FiniteAlgebra.Transport

open InvariantFlag

variable {K G V X : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [DecidableEq G] [DecidableEq X] [Fintype X]
  (σ : RightAction G X) (xs : List X) (s : List G) (q : ℕ)

section Subspace

variable [DecidableEq (Submodule K V)] {ρ : LinearRight K G V} {n d : ℕ}
  (F : InvariantFlag ρ n d) (U Z : Submodule K V)

def flagTransport : Option (GeneratorCoset G) :=
  sequence ρ.subspaces σ xs (capacity q d) ⟨s,1⟩ (F.table U Z (n+1))

variable [Finite K] [FiniteDimensional K V] (hσ : Function.Injective σ.toPerm)
    (hx : ∀ x, x ∈ xs) (hq : q = Nat.card K)
include hσ hx hq

theorem flagTransport_correct :
    answers (flagTransport σ xs s q F U Z) =
      {g | g ∈ listGroup s ∧ ρ.subspaces.act U g = Z} := by
  subst q
  ext g
  rw [flagTransport, sequence_correct _ _ _ _ hσ hx _ _ (F.table_local U Z _ le_rfl), F.table_hits]
  change g ∈ RightSet (listGroup s) 1 ∧ _ ↔ _
  rw [mem_rightSet, inv_one, mul_one]
  rfl

theorem flagTransport_length {a : GeneratorCoset G} (ha : flagTransport σ xs s q F U Z = some a) :
    a.generators.length ≤ max s.length (Nat.card X * Nat.card X) := by
  subst q
  exact sequence_length _ _ _ _ hσ hx _ _ (F.table_local U Z _ le_rfl) a ha

end Subspace

section Affine

variable [DecidableEq (Submodule K (V × K))] {ρ : LinearRight K G V} {n d : ℕ}
  {f : G → V} {hf : ρ.Cocycle f} (F : InvariantFlag (ρ.homogenize f hf) n d) (v w : V)

def affineTransport : Option (GeneratorCoset G) :=
  flagTransport σ xs s q F (LinearRight.graphLine K v) (LinearRight.graphLine K w)

theorem affineTransport_correct [Finite K] [FiniteDimensional K V]
    (hσ : Function.Injective σ.toPerm) (hx : ∀ x, x ∈ xs) (hq : q = Nat.card K) :
    answers (affineTransport σ xs s q F v w) =
      {g | g ∈ listGroup s ∧ (ρ.affine f hf).act v g = w} := by
  rw [affineTransport, flagTransport_correct σ xs s q _ _ _ hσ hx hq]
  exact Set.ext (fun g => and_congr_right' (ρ.homogenize_iff f hf v w g))

end Affine

end GI.FiniteAlgebra.Transport
