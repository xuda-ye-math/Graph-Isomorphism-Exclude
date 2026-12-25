module

public import GITheory.Auxiliary.Common.Constraints

@[expose] public section

/-!
# Simultaneous change of the two history origins

The shifts over the identity are actual computed labels. They can be
different from the two representatives specifying the cosets.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable {R A B} (s : R.Supports A) (w : R.flip.Supports B)
    {p q a b d t u : Mˣ} {g : G} {h : H}

include s in
theorem change_first (ha : R.Label A 1 a) : R.Label A g (p*a) ↔ R.Label A g p := by
  constructor
  · intro hp
    simpa only [inv_one,mul_one,mul_inv_cancel_right] using s.mul hp (s.inv ha)
  · intro hp
    simpa only [mul_one] using s.mul hp ha

include w in
theorem change_second (hb : R.flip.Label B 1 (turn b)) :
    R.flip.Label B h (turn (b*q)) ↔ R.flip.Label B h (turn q) := by
  rw [turn_mul]
  exact change_first w hb

variable [Finite M] {C D : Subalgebra F M}

theorem first_condition (ha : (a*d⁻¹).val ∈ C) : ((p*a)*d⁻¹).val ∈ C ↔ p.val ∈ C := by
  rw [mul_assoc]
  exact ⟨fun h => by simpa only [← Units.val_mul,mul_inv_cancel_right] using C.mul_mem h (inverse_mem C ha),fun h => C.mul_mem h ha⟩

theorem second_condition (hb : (t⁻¹*b).val ∈ D) : (t⁻¹*(b*q)).val ∈ D ↔ q.val ∈ D := by
  rw [← mul_assoc]
  exact ⟨fun h => by simpa only [← Units.val_mul,inv_mul_cancel_left] using D.mul_mem (inverse_mem D hb) h,fun h => D.mul_mem hb h⟩

include s w in
theorem recenter (ha : R.Label A 1 a) (hb : R.flip.Label B 1 (turn b))
    (hc : (a*d⁻¹).val ∈ C) (hd : (t⁻¹*b).val ∈ D) :
    R.impose A B C D d t u = R.atPair A B C D (b⁻¹*u*a⁻¹) := by
  ext z
  constructor
  · rintro ⟨p,q,hp,hq,hc',hd',rfl⟩
    refine ⟨p*a⁻¹,b⁻¹*q,(change_first s ha).mp ?_,(change_second w hb).mp ?_,
      (first_condition hc).mp ?_,(second_condition hd).mp ?_,?_⟩
    · rwa [inv_mul_cancel_right]
    · rwa [mul_inv_cancel_left]
    · rwa [inv_mul_cancel_right]
    · rwa [mul_inv_cancel_left]
    · simp only [mul_assoc]
  · rintro ⟨p,q,hp,hq,hc',hd',he⟩
    refine ⟨p*a,b*q,(change_first s ha).mpr hp,(change_second w hb).mpr hq,
      (first_condition hc).mpr hc',(second_condition hd).mpr hd',?_⟩
    rw [mul_assoc,← mul_assoc q,he,inv_mul_cancel_right,mul_inv_cancel_left]

end Regular

end GI.Auxiliary.Common
