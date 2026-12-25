module

public import GITheory.Group.Height.Outer.PSp.Field.Inner

@[expose] public section

/-!
# Two conjugacy classes suffice for a metabelian outer group

An orbit of size at most two has abelian permutation image. Thus a
commutator of arbitrary automorphisms is already in the line-preserving
subgroup, and a second commutator is inner.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic GI.Simple
open scoped commutatorElement

variable {T : Type*} [Group T] [Finite T]

theorem derived_of_index_two (U : Subgroup (MulAut T)) (hu : U.index ≤ 2)
    (hc : ∀ a ∈ U, ∀ b ∈ U, ⁅a,b⁆ ∈ inner T) :
    Subgroup.derivedSeries (Outer T) 2 = ⊥ := by
  classical
  let := Fintype.ofFinite (MulAut T ⧸ U)
  rw [U.index_eq_card] at hu
  have hp : Subgroup.derivedSeries (Equiv.Perm (MulAut T ⧸ U)) 1 = ⊥ :=
    le_bot_iff.mp (alternatingGroup.commutator_perm_le.trans
      (alternatingGroup.eq_bot_of_card_le_two hu).le)
  have hk := Subgroup.map_derivedSeries_le_derivedSeries (MulAction.toPermHom (MulAut T) (MulAut T ⧸ U)) 1
  rw [hp,le_bot_iff,Subgroup.map_eq_bot_iff,← U.normalCore_eq_ker] at hk
  have h := hk.trans U.normalCore_le
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective (inner T)),
    Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk',Subgroup.derivedSeries_succ]
  exact Subgroup.commutator_le.mpr fun a ha b hb => hc a (h ha) b (h hb)

theorem metabelian_of_recognition {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite F] [Finite E] [IsSimpleGroup T] [Group.IsPerfect T] {ℓ : E →ₗ[F] F}
    (hℓ : ℓ 1 = 1) (q : Sp ℓ →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Sp ℓ)) (hn : 2 ≤ Module.finrank F E)
    (U : Subgroup (MulAut T)) (hu : U.index ≤ 2)
    (h : ∀ e ∈ U, ∀ (v : E × E) (c : F), ∃ (w : E × E) (d : F),
      e (q (scaled ℓ v c)) = q (scaled ℓ w d)) :
    Subgroup.derivedSeries (Outer T) 2 = ⊥ :=
  derived_of_index_two U hu
    (fun e he e' he' => commutator_inner hℓ q hq hk hn e e' (h e he) (h e' he'))

end GI.Height.OuterBudget.Symp
