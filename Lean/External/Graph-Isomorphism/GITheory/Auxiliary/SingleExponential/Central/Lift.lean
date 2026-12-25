module

public import GITheory.Auxiliary.SingleExponential.Central.Carmichael
public import GITheory.Group.Semisimple.CentralProjection

@[expose] public section

/-!
# Lifting a cubic element by a commutator

For an inverter and a cubic element, the commutator projects to the
original cubic element. Its cube is already one upstairs. Two commuting
inverters give the same element, independently of the lifts chosen in
the central extension.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Subgroup
open scoped commutatorElement

variable {E G : Type*} [Group E] [Group G]

theorem conjugate (p : E →* G) (x y : E) :
    p (MulAut.conj x y) = MulAut.conj (p x) (p y) := by
  rw [MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]

theorem inverted {r x : G} (hx : x ^ 3 = 1) (hr : MulAut.conj r x = x⁻¹) : ⁅r,x⁆ = x := by
  rw [commutatorElement_def,← MulAut.conj_apply,hr,← mul_inv_rev,Relations.square hx,inv_inv]

variable (p : E →* G) (hc : p.ker ≤ center E)

include hc

theorem fixed {x : E} (hx : p x = 1) (r : E) : MulAut.conj r x = x := by
  rw [MulAut.conj_apply,mem_center_iff.mp (hc (MonoidHom.mem_ker.mpr hx)) r,mul_inv_cancel_right]

theorem commute {x y : E} (h : p x = p y) : Commute x y :=
  commutatorElement_eq_one_iff_commute.mp
    ((CentralProjection.commutator_eq_left p hc h y).trans (commutatorElement_self y))

variable {r t u : E} (hu : (p u) ^ 3 = 1)
    (hr : MulAut.conj (p r) (p u) = (p u)⁻¹)

include hu hr

omit hc in
theorem project : p ⁅r,u⁆ = p u := by
  rw [map_commutatorElement,inverted hu hr]

theorem cube : ⁅r,u⁆ ^ 3 = 1 := by
  have h := commute p hc (project p hu hr).symm
  rw [h.commutatorElement_pow_right]
  exact (CentralProjection.commutator_eq p hc rfl (show p (u^3) = p 1 by
    rw [map_pow,hu,map_one])).trans (commutatorElement_one_right r)

theorem reverse (ht : MulAut.conj (p t) (p u) = (p u)⁻¹) (htr : Commute (p t) (p r)) :
    MulAut.conj t ⁅r,u⁆ = ⁅r,u⁆⁻¹ := by
  have he : p (MulAut.conj t r) = p r := by
    rw [conjugate,MulAut.conj_apply,htr.eq,mul_inv_cancel_right]
  have hf : p (MulAut.conj t u) = p u⁻¹ := by rw [conjugate,ht,map_inv]
  have h := commute p hc (project p hu hr).symm
  rw [map_commutatorElement,CentralProjection.commutator_eq p hc he hf,
    commutatorElement_inv_right,← commutatorElement_inv,h.inv_left.inv_right.eq,inv_mul_cancel_right]

theorem agree (ht : MulAut.conj (p t) (p u) = (p u)⁻¹) (htr : Commute (p t) (p r)) :
    ⁅r,u⁆ = ⁅t,u⁆ :=
  (inverted (cube p hc hu hr) (reverse p hc hu hr ht htr)).symm.trans
    (CentralProjection.commutator_eq p hc rfl (project p hu hr))

omit hu hr in
theorem sign {x y : E} (hp : p ((x*y)^2) = 1)
    (hx : MulAut.conj r x = x⁻¹) (hy : MulAut.conj r y = y⁻¹) :
    ((x*y)^2)^2 = 1 := by
  have hm := fixed p hc hp x⁻¹
  rw [map_pow,MulAut.conj_apply,inv_mul_cancel_left,inv_inv] at hm
  have he := fixed p hc hp r
  rw [map_pow,map_mul,hx,hy,← mul_inv_rev,inv_pow,hm] at he
  rw [pow_two]
  exact (congrArg (· * (x*y)^2) he.symm).trans (inv_mul_cancel _)

end GI.Auxiliary.SingleExponential.Central
