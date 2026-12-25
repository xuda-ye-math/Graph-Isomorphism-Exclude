module

public import GITheory.LogSquared.Models.Direct
public import GITheory.LogSquared.Models.Paired
public import GITheory.Group.Height.Outer.Orthogonal.Odd.Projective

@[expose] public section

/-!
# Regular polar models and the odd symplectic alternative
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.Orthogonal Module

variable [Finite T] [Nontrivial T]

theorem orthogonal_sizes [Finite F] {V : Type} [AddCommGroup V] [Module F V]
    [Finite V] {Q : QuadraticForm F V} (hQ : Q.radical = ⊥) (hm : 20 ≤ finrank F V)
    (p : omegaGroup Q →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (omegaGroup Q)) : Sizes T F (finrank F V) := by
  obtain ⟨k,_,Z,_,_,_,R,e,_,hn,ht,he⟩ := paired hQ (by omega)
  obtain ⟨L,q,hl,_,hc⟩ := pullback e he (le_refl (omegaGroup Q)) p hp hk
  exact from_derived hm (by omega : finrank F V ≤ 8*k) (contains_orthogonal R) hl q hc

theorem orthogonal_case (h : Simple.ProjectiveOrthogonal.{0,0} T) : Cheap T ∨ Large T := by
  obtain ⟨F,V,_,_,_,_,_,Q,hQ,hn,⟨e⟩⟩ := h
  obtain ⟨p,hp,hk⟩ := quotient e
  by_cases hm : 20 ≤ finrank F V
  · by_cases hr : Q.polarBilin.Nondegenerate
    · exact .inr (.orthogonal Q hQ hr e (orthogonal_sizes hQ hm p hp hk.le))
    obtain ⟨hc,ho⟩ := Height.OuterBudget.Quad.OddSpace.singular hQ hr
    rcases Height.OuterBudget.Quad.odd_characteristic_two Q hQ hn hc ho e with
      ⟨_,hs,_⟩ | hsp
    · omega
    exact symplectic hsp
  left
  let _ : Finite (omegaGroup Q) := Finite.of_injective (fun g : omegaGroup Q => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have ht := Simple.linear_order (fun g : omegaGroup Q => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) p hp
  rw [natCard_eq_pow_finrank (K := F) (V := V), ← pow_mul] at ht
  apply bounded (lt_of_not_ge hm) ht
  intro d hd
  exact square_field hd (Orthogonal.field_size hQ hn le_rfl p hp hk.le hd)

end GI.LogSquared.Models

