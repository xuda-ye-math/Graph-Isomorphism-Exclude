module

public import GITheory.LogSquared.Classical.PolarOrder
public import GITheory.LogSquared.Classical.PolarTriple

@[expose] public section

/-!
# The index of a four-plane stabilizer
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.Simple.OuterOrder
variable [Finite W] [Finite F]

attribute [local instance] finiteAut
variable {V : Type u} [AddCommGroup V] [Module F V] [Finite V] {R : QuadraticForm F V}
    (A : Frame Q R)

structure Counted : Prop where
  inj : Function.Injective A.H
  size : Nat.card (group Q) ≤ Nat.card F ^ (6*finrank F W) * Nat.card (group R)
  dim : finrank F W = 6 + finrank F V

theorem counted_triple (P : Plane Q) (S : Plane P.tail) (T : Plane S.tail) :
    Counted (triple P S T) := by
  have a := P.dimension
  have b := S.dimension
  have c := T.dimension
  refine ⟨(extend_injective P).comp ((extend_injective S).comp (extend_injective T)),?_,by omega⟩
  let m := finrank F W
  have i := card_step P (m := m) le_rfl
  have j := card_step S (m := m) (by unfold m; omega)
  have k := card_step T (m := m) (by unfold m; omega)
  refine i.trans ((Nat.mul_le_mul_left _ (j.trans (Nat.mul_le_mul_left _ k))).trans ?_)
  simp only [← mul_assoc,← pow_add]
  rw [show 2*m+(2*m+2*m) = 6*finrank F W by unfold m; omega]

theorem deeper_index (hc : Counted A) (hr : R.polarBilin.Nondegenerate) (D : Plane R) :
    (A.H.comp (extend D)).range.index ≤ Nat.card F ^ (8*finrank F W + 36) := by
  let j := A.H.comp (extend D)
  have h : Nat.card (omegaGroup D.tail) = Nat.card j.range :=
    Nat.card_congr (MonoidHom.ofInjective (f := j) (hc.inj.comp (extend_injective D))).toEquiv
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α := j.range))
  rw [Subgroup.index_mul_card,← h]
  have u : Nat.card (omegaGroup Q) ≤ Nat.card (group Q) :=
    Nat.card_le_card_of_injective (Subgroup.inclusion (Subgroup.commutator_le_self _))
      (Subgroup.inclusion_injective _)
  have i := card_step D (m := finrank F W) (by have := hc.dim; omega)
  have k := derived_size (Levi.tail_nondeg D hr)
  refine (u.trans hc.size).trans ((Nat.mul_le_mul_left _ (i.trans
    (Nat.mul_le_mul_left _ k))).trans ?_)
  simp only [← mul_assoc,← pow_add]
  rw [← add_assoc,show 6*finrank F W + 2*finrank F W = 8*finrank F W by omega]

end GI.LogSquared.Classical.Polar
