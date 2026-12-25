module

public import GIReduce.Algebra.Finite.Nonunit.Twisted

@[expose] public section

/-!
# Output equations for the two branches

The normalization input is a unit in the fixed field, observed in the
top field. Its image is exactly the inverse of the scalar obtained by a
linear preimage computation. This avoids a second coordinate system.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Twisted

open Module GI.FiniteAlgebra GI.FiniteAlgebra.Nonunit

variable {p e : ℕ} [Fact p.Prime] {L B : Type}
    [Field L] [Algebra (ZMod p) L] [Ring B] [Algebra (ZMod p) B]
    [Finite L] [Nontrivial B] [DecidableEq L]
    (φ : L →ₐ[ZMod p] B) (d : Coordinates (ZMod p) B) (c : Basis (Fin e) (ZMod p) L)

theorem norm_input (hm : Maximal φ) (i : ℕ) (y : B) (hu : i < e)
    (h : GI.FiniteAlgebra.Nonunit.First φ i y) (hy : IsUnit y) :
    ∃ v : (fixedField (ZMod p) L i)ˣ,
      (includeUnits (fixedField (ZMod p) L i) L v : L) =
        (((Coordinates.fromBasis c).solve d φ.toLinearMap (y ^ (e / i))).getD 0)⁻¹ ∧
      φ (normPreimage p c (e / i) (p ^ i - 1) (p ^ e - 1) v) * y - 1 =
        (normalize φ d c hm i y hu h hy).val := by
  obtain ⟨hi,hz,ht,hf⟩ := h
  refine ⟨_,?_,rfl⟩
  rfl

variable [Finite B] (hm : Maximal φ) (hp : ¬Function.Surjective φ)

def answer : ℕ × B :=
  (scan φ d (Coordinates.fromBasis c) p (e-1)).getD (0,0)

omit [Nontrivial B] [DecidableEq L] [Finite B] in
include hm hp in
theorem answer_spec :
    (answer φ d c).1 < e ∧
      GI.FiniteAlgebra.Nonunit.First φ (answer φ d c).1 (answer φ d c).2 :=
  scan_full φ d (Coordinates.fromBasis c) (Nat.card_zmod _).symm
    ((finrank_eq_card_basis c).trans (Fintype.card_fin _)).symm hm hp

def inverseTest : Option B :=
  d.solve d (LinearMap.mulLeft (ZMod p) (answer φ d c).2) 1

theorem missing (hs : inverseTest φ d c = none) :
    (answer φ d c).2 = (twisted φ d c hm hp).val := by
  dsimp only [twisted]
  split
  · rename_i w hw
    cases hs.symm.trans hw
  · rfl

theorem found {w : B} (hs : inverseTest φ d c = some w) :
    ∃ hy : IsUnit (answer φ d c).2,
      (normalize φ d c hm (answer φ d c).1 (answer φ d c).2
        (answer_spec φ d c hm hp).1 (answer_spec φ d c hm hp).2 hy).val =
        (twisted φ d c hm hp).val := by
  refine ⟨IsUnit.of_mul_eq_one w (d.solve_some d (LinearMap.mulLeft (ZMod p)
    (answer φ d c).2) 1 hs),?_⟩
  dsimp only [twisted]
  split
  · rfl
  · rename_i hw
    cases hs.symm.trans hw

end GI.RAM.Quartic.Nonunit.Twisted
