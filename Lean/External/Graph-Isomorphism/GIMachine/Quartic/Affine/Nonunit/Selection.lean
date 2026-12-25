module

public import GIReduce.Algebra.Finite.Nonunit.Inspect

@[expose] public section

/-!
# Observable branches of the nonunit inspection

The field outcome is encoded by absence. On failure of the nilpotent
test the ring is reduced, so the primitive labels can be enumerated.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open GI.FiniteAlgebra GI.FiniteAlgebra.Solvable
open GI.FiniteAlgebra.Nonunit (Result inspect witness witness_none)

variable {B A : Type} [Ring B] {p : ℕ} [Fact p.Prime]

def out : Result B → Option B
  | .field _ => none
  | .found x _ _ => some x

variable [CommRing A] [Algebra (ZMod p) A] [Finite A] [Nontrivial A]
    [Nontrivial B] [Algebra (ZMod p) B] (φ : A →ₐ[ZMod p] B)
    (d : Coordinates (ZMod p) A) (h : Function.Injective φ) (next : IsDomain A → Result B)

omit [Nontrivial A] [Finite A] in
theorem empty_reduced (he : witness d (nilRows d) = none) : IsReduced A := by
  apply reduced_of_ker (p := p)
  intro x hx
  have hm := (nilRows_exact d x).mpr hx
  rwa [witness_none d he,Submodule.mem_bot] at hm

theorem inspect_found (x : A) (he : witness d (nilRows d) = some x) :
    out (inspect φ d h next) = some (φ x) := by
  unfold inspect
  split
  · next y hy =>
      have hxy := Option.some.inj (hy.symm.trans he)
      subst y
      have aux {P Q : Prop} (pq : P ∧ Q) (f : P → Q → Result B) :
          And.casesOn (motive := fun _ => Result B) pq f = f pq.1 pq.2 := by cases pq; rfl
      rw [aux]
      · rfl
      obtain ⟨hx,hn⟩ := GI.FiniteAlgebra.Nonunit.witness_some d he
      have hp := (nilRows_exact d x).mp (row_mem hx)
      have hm : IsNilpotent (φ x) := ⟨p,by rw [← map_pow,hp,map_zero]⟩
      exact ⟨GI.FiniteAlgebra.Nonunit.nonzero φ h hn,hm.not_isUnit⟩
  · next hy => simp [he] at hy

variable [IsReduced A]

theorem inspect_unique (he : witness d (nilRows d) = none) [Subsingleton (Label A)] :
    out (inspect φ d h next) = out (next domain_of_unique) := by
  let _ := d.decEq
  let _ := labelType d
  have ht : Fintype.card (Label A) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  unfold inspect
  split
  · next y hy => simp [he] at hy
  · rw [dite_eq_left ht]

theorem inspect_split (he : witness d (nilRows d) = none) [Nontrivial (Label A)] :
    let _ := d.decEq
    ∀ hn : labels d ≠ [], out (inspect φ d h next) = some (φ ((labels d).head hn)) := by
  let _ := d.decEq
  let _ := labelType d
  have ht : ¬Fintype.card (Label A) ≤ 1 := not_le.mpr Fintype.one_lt_card
  intro _ hn
  unfold inspect
  split
  · next y hy => simp [he] at hy
  · rw [dite_eq_right ht]
    rfl

end GI.RAM.Quartic.Nonunit
