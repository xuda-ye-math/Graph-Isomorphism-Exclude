module

public import GITheory.Group.Height.Outer.PSL.Star.Action

@[expose] public section

/-!
# Projective tests for both incidences

Two elementary transvections commute exactly when both cross evaluations
vanish. Commutation with the conjugate by the other transvection detects
whether at least one of the two evaluations vanishes.
-/

namespace GI.Height.OuterBudget.Star.Ray

open Matrix GI.LinearRoot

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {r s : Ray F (ι → F)} {z w : ProjectiveSpecialLinearGroup ι F}
local notation "V" => (ι → F)
local notation "S" => SpecialLinearGroup ι F
local notation "π" => proj ι F

theorem lift_eq [Fintype F] {a b : S}
    (ha : a ^ Fintype.card F = 1) (hb : b ^ Fintype.card F = 1)
    (h : π a = π b) : a = b := by
  let c := a⁻¹ * b
  have hc : c ∈ Subgroup.center (SpecialLinearGroup ι F) := QuotientGroup.eq.mp h
  have he : a * c = b := mul_inv_cancel_left _ _
  have hz : Commute a c := Subgroup.mem_center_iff.mp hc _
  rw [← he,hz.mul_pow,ha,one_mul,central_power c hc] at hb
  rwa [hb,mul_one] at he

theorem lift_commute [Fintype F] {a b : S}
    (ha : a ^ Fintype.card F = 1) (h : Commute (π a) (π b)) : Commute a b := by
  refine mul_inv_eq_iff_eq_mul.mp ?_ |>.symm
  have he : π (MulAut.conj b a) = π a := by
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,← h.eq,mul_inv_cancel_right]
  exact lift_eq (a := MulAut.conj b a) (by rw [← map_pow,ha,map_one]) ha he

theorem composition {a b : S} (ha : ∀ t : V, a • t = t + r.f t • r.v)
    (hb : ∀ t : V, b • t = t + s.f t • s.v) (t : V) :
    (a*b) • t = t + s.f t • s.v + r.f t • r.v + (s.f t * r.f s.v) • r.v := by
  rw [mul_smul,ha,hb,map_add,map_smul,smul_eq_mul,add_smul,← add_assoc]

theorem forward_zero {a b : S} (ha : ∀ t : V, a • t = t + r.f t • r.v)
    (hb : ∀ t : V, b • t = t + s.f t • s.v) (h : Commute a b) : r.f s.v = 0 := by
  have aux (t : V) : (s.f t * r.f s.v) • r.v = (r.f t * s.f r.v) • s.v := by
    have he := congrArg (fun g : S => g • t) h.eq
    rw [composition ha hb,composition hb ha,add_right_comm t] at he
    exact add_left_cancel he
  by_contra hn
  have hz := aux r.v
  rw [r.kill,zero_mul,zero_smul,smul_eq_zero,mul_eq_zero] at hz
  have he := (hz.resolve_right r.v_ne).resolve_right hn
  obtain ⟨t,ht⟩ := s.exists_one
  have h1 := aux t
  rw [he,mul_zero,zero_smul,ht,one_mul,smul_eq_zero] at h1
  exact hn (h1.resolve_right r.v_ne)

theorem Rep.commute [Finite F] (hr : r.Rep z) (hs : s.Rep w) :
    Commute z w ↔ r.f s.v = 0 ∧ s.f r.v = 0 := by
  let := Fintype.ofFinite F
  obtain ⟨a,rfl,ha⟩ := hr
  obtain ⟨b,rfl,hb⟩ := hs
  constructor
  · intro h
    have he := lift_commute (run_card ha) h
    exact ⟨forward_zero ha hb he,forward_zero hb ha he.symm⟩
  rintro ⟨e,f⟩
  apply Commute.map _ π
  apply eq_of_apply
  intro t l
  rw [composition ha hb,composition hb ha,e,f,mul_zero,mul_zero,zero_smul,zero_smul,
    add_right_comm t]

theorem Rep.conjugate_commute [Finite F] (hr : r.Rep z) (hs : s.Rep w) :
    Commute z (w*z*w⁻¹) ↔ r.f s.v = 0 ∨ s.f r.v = 0 := by
  obtain ⟨b,rfl,hb⟩ := hs
  rw [hr.commute (hr.shift b)]
  change r.f (b • r.v) = 0 ∧ r.f (b⁻¹ • r.v) = 0 ↔ _
  rw [run_inv hb,hb,map_add,map_sub,map_smul,r.kill,smul_eq_mul,
    zero_add,zero_sub,neg_eq_zero,mul_eq_zero,and_self,or_comm]

end GI.Height.OuterBudget.Star.Ray
