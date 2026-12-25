module

public import GITheory.LogSquared.Classical.PolarSpan

@[expose] public section

/-!
# The invariant commutator factors through the polar form
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

namespace Heads
variable (B : Heads Q G) (D : Extension G E) (P : Plane Q)

def centralValue (t : F) := B.C D P.u (t • P.v)

theorem central_add (a b : F) : B.centralValue D P (a+b) =
    B.centralValue D P a * B.centralValue D P b := by
  rw [centralValue,add_smul,B.add_second]
  rfl

theorem central_zero : B.centralValue D P 0 = 1 := by
  have h := B.central_add D P 0 0
  rw [zero_add] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

theorem central_over (t : F) : D.π (B.centralValue D P t) = B.Z t := by
  rw [centralValue,B.project_C,polar_smul_right,P.dual,smul_eq_mul,mul_one]

variable {P} (A : Chart P)
include A

theorem axis_zero (t : F) : B.C D P.u (t • P.u) = 1 := by
  obtain ⟨w,c,rfl⟩ := A.pair t
  obtain ⟨h,hu,_,hw⟩ := A.upper c
  have hm := B.invariant D h P.u w.val
  rw [hu,hw,B.add_second] at hm
  exact mul_left_cancel (hm.trans (mul_one _).symm)

theorem rest_zero (c : P.rest) : B.C D P.u c.val = 1 := by
  obtain ⟨h,hu,hv,_⟩ := A.upper c
  have hm := B.invariant D h P.u P.v
  rw [hu,hv,B.add_second,B.axis_zero D A,mul_one,B.add_second] at hm
  exact mul_left_cancel (hm.trans (mul_one _).symm)

theorem first_row (w : W) : B.C D P.u w = B.centralValue D P (polar Q P.u w) := by
  obtain ⟨x,rfl⟩ := P.surjective w
  rw [P.second]
  change B.C D P.u (x.1.1 • P.u + x.1.2 • P.v + x.2.val) = _
  rw [B.add_second,B.rest_zero D A,mul_one,B.add_second,B.axis_zero D A,one_mul]
  rfl

theorem factor (v w : W) : B.C D v w = B.centralValue D P (polar Q v w) := by
  have zero : B.C D 0 w = 1 := by
    have he := B.add_first D 0 0 w
    rw [zero_add] at he
    exact (mul_left_cancel ((mul_one _).trans he)).symm
  let S : AddSubgroup W := {
    carrier := {x | B.C D x w = B.centralValue D P (polar Q x w)}
    zero_mem' := by
      change B.C D 0 w = _
      rw [zero,polar_zero_left,B.central_zero]
    add_mem' := by
      intro a b ha hb
      change B.C D (a+b) w = _
      rw [B.add_first,polar_add_left,add_comm,B.central_add]
      exact congrArg₂ (· * ·) hb ha
    neg_mem' := by
      intro a ha
      change B.C D (-a) w = _
      apply mul_left_cancel (a := B.C D a w)
      rw [← B.add_first,neg_add_cancel,zero,show B.C D a w =
        B.centralValue D P (polar Q a w) from ha,← B.central_add,
        ← polar_add_left,add_neg_cancel,polar_zero_left,B.central_zero] }
  apply A.span S _ v
  intro h
  obtain ⟨z,rfl⟩ := h.val.surjective w
  have hi := (mem_group Q h.val).mp (Subgroup.commutator_le_self _ h.property)
  change B.C D (h.val P.u) (h.val z) = B.centralValue D P (polar Q (h.val P.u) (h.val z))
  rw [B.invariant,B.first_row D A]
  simp only [polar,← map_add,hi]

end Heads

end GI.LogSquared.Classical.Polar
