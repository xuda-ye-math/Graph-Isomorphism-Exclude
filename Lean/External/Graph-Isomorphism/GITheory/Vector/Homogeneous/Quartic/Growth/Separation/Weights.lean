module

public import GITheory.Algebra.Finite.Solvable.Degree

@[expose] public section

/-!
# Separating cosets after a central extension

Only differences of commutators have to act injectively. These
commutators still lie in the original scalar subgroup A even if the
new center is larger. The cosets are taken modulo a subgroup Z that
contains the new center.
-/

namespace GI.Quartic.Separation

open Module Subgroup GI.Linear GI.Linear.Core GI.FiniteAlgebra.Solvable
open scoped commutatorElement

variable {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    {H : Subgroup (U ≃ₗ[F] U)} {A X Z : Subgroup H}
    (hd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Function.Injective (op H x - op H y))
    (hc : A ≤ centralizer (X : Set H)) (hb : ⁅X,X⁆ ≤ A)
    (hz : X ⊓ centralizer (X : Set H) ≤ Z)

include hd hc hb hz

theorem weights {g k : X}
    (hne : (g : X ⧸ Z.subgroupOf X) ≠ (k : X ⧸ Z.subgroupOf X)) :
    ∃ f : End F (End F U), (∀ l : X, ∀ T ∈ weight l, f T ∈ weight l) ∧
      (∀ T ∈ weight k, f T = 0) ∧ (∀ T ∈ weight g, f T = 0 → T = 0) := by
  obtain ⟨a,ha,he⟩ := different hz hne
  have hm (l : X) : ⁅a,l.val⁆ ∈ A := Subgroup.commutator_le.mp hb a ha _ l.property
  let f := a.val.conj.toLinearMap - LinearMap.mulLeft F (op H ⁅a,k.val⁆)
  have eval (l : X) (T : End F U) (ht : T ∈ weight l) :
      f T = op H ⁅a,l.val⁆ * T - op H ⁅a,k.val⁆ * T :=
    congrArg (fun x => x - op H ⁅a,k.val⁆ * T) (ht a ha)
  refine ⟨f,?_,?_,?_⟩
  · intro l T ht
    rw [eval l _ ht]
    exact (weight l).sub_mem (preserves hc (hm l) _ ht) (preserves hc (hm k) _ ht)
  · intro T ht
    rw [eval k _ ht,sub_self]
  · intro T ht hf
    rw [eval g _ ht,← sub_mul] at hf
    have hi := hd _ (hm g) _ (hm k) he
    exact LinearMap.ext fun x => hi
      ((congrArg (fun v : End F U => v x) hf).trans (map_zero _).symm)

theorem degree [Nontrivial U] [Finite U] : Z.relIndex X ≤ (finrank F U)^2 := by
  let _ := Fintype.ofFinite (X ⧸ Z.subgroupOf X)
  let g := fun q : X ⧸ Z.subgroupOf X => q.out
  have hi : LinearIndependent F (fun i => op H (g i).val) := by
    apply linearIndependent_iff'.mpr
    intro s c e i hi
    have hs := independent_of_separation (fun j => weight (g j)) (by
      intro j k hjk
      have hn : (g j : X ⧸ Z.subgroupOf X) ≠ (g k : X ⧸ Z.subgroupOf X) := by
        simpa only [g,Quotient.out_eq] using hjk
      obtain ⟨f,hf,hk,hj⟩ := weights hd hc hb hz hn
      exact ⟨f,fun l => hf (g l),hk,hj⟩) s
      (fun j => c j • op H (g j).val)
      (fun j => (weight _).smul_mem _ (op_mem_weight _)) e i hi
    apply (smul_eq_zero.mp hs).resolve_right
    intro he
    obtain ⟨v,hv⟩ := exists_ne (0 : U)
    exact hv ((g i).val.val.injective
      ((congrArg (fun u : End F U => u v) he).trans (map_zero _).symm))
  change Nat.card (X ⧸ Z.subgroupOf X) ≤ _
  rw [Nat.card_eq_fintype_card,pow_two,← Module.finrank_linearMap F F U U]
  exact hi.fintype_card_le_finrank

end GI.Quartic.Separation
