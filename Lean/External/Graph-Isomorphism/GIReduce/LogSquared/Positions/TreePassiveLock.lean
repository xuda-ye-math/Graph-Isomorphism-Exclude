module

public import GIReduce.LogSquared.Positions.TreePassiveCentral

@[expose] public section

/-!
# Correct a perfect subgroup inside one batch with central invisible labels
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I Q : Type} [Group S] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (π : S →* Q) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable [Fintype I] [DecidableEq I] {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x y : V) (B : Finset I) (K : Subgroup S)
    (E : R.Corrections ⊤ (R.orbitSpan K x)) (t : ℕ)

variable (P : Subgroup S) [Group.IsPerfect P] (h : Labels A π f)
    (hc : R.Commutes K (supported π f B)) (hB : P ≤ supported π f B)
    (hh : ∀ g ∈ P, g ∈ Batch.homogeneous E (supported π f B)
      (Focus.marksAt A (sourceGroup R K x).subtype B t Test.familyCap))

include h hc hh hB in
theorem locked [Finite S] [∀ i, Finite (A.E i)] [Finite F] [Module.Finite F V] [Module.Finite F C]
    (main : CFSG) (hm : A.movement P ≤ 4*t) : ∀ g ∈ P, g ∈ mixedSet R.action C x x := by
  let H := sourceGroup R K x
  let U := R.orbitSpan K x
  let _ : Finite (End F U) := Module.finite_of_finite F
  let _ : Finite (RowEnd F U) := Finite.of_injective _ MulOpposite.unop_injective
  have hp : P ≤ H := by
    intro g hg
    obtain ⟨v,_,rfl⟩ := hh g hg
    exact v.property
  let τ := inside π f B H P hp hB
  have hmov : A.movement ((H.subtype.comp (lock π f B H).subtype).comp τ).range ≤ 4*t :=
    (inside_range π f B H P hp hB).symm ▸ hm
  intro g hg
  let z : P := ⟨g,hg⟩
  apply R.corrects (E.carries (τ z).val) (outsideSource R K x)
  refine Focus.separate A H.subtype B (lock π f B H) E.unitSection τ main
    (central A π f h B H) hmov ?_ z
  intro v i
  obtain ⟨u,hu,he⟩ := homogeneous_operators E _ _ hc (hh v.val v.property) (hB v.property)
  have hz : u = (τ v).val := Subtype.ext hu
  rw [hz] at he
  exact he i

end Passive

end Mixed
end GI.LogSquared.Positions
end

