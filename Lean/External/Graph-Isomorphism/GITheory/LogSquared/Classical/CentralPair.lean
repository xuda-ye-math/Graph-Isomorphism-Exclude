module

public import GITheory.LogSquared.Classical.CentralWords
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

/-!
# Commutators independent of all scalar choices
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

structure Extension (G E : Type*) [Group G] [Group E] where
  π : E →* G
  kernel : π.ker ≤ Subgroup.center E
  lift : G → E
  over : ∀ g, π (lift g) = g

namespace Extension
variable (D : Extension G E)

def pair (x y : G) := ⁅D.lift x,D.lift y⁆

theorem project (x y : G) : D.π (D.pair x y) = ⁅x,y⁆ := by
  rw [pair,map_commutatorElement,D.over,D.over]

theorem independent {a b : E} {x y : G} (ha : D.π a = x) (hb : D.π b = y) :
    ⁅a,b⁆ = D.pair x y := by
  have h (t : E) (u : G) (he : D.π t = u) : (D.lift u)⁻¹ * t ∈ Subgroup.center E :=
    D.kernel (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,D.over,he,inv_mul_cancel]))
  simpa only [mul_inv_cancel_left,pair] using Words.cancellation (x := D.lift x)
    (y := D.lift y) (h a x ha) (h b y hb)

theorem transport (a : E) (x y : G) :
    MulAut.conj a (D.pair x y) = D.pair (MulAut.conj (D.π a) x) (MulAut.conj (D.π a) y) := by
  rw [pair,map_commutatorElement]
  apply D.independent <;> simp [MulAut.conj_apply,D.over]

theorem swap (x y : G) : D.pair x y = (D.pair y x)⁻¹ := by
  rw [pair,pair,commutatorElement_inv]

theorem central_pair {x y : G} (h : Commute x y) : D.pair x y ∈ Subgroup.center E :=
  D.kernel (MonoidHom.mem_ker.mpr ((D.project x y).trans
    (commutatorElement_eq_one_iff_mul_comm.mpr h.eq)))

theorem conj_fixed {x y : E} (h : Commute x y) : MulAut.conj x y = y := by
  rw [MulAut.conj_apply,h.eq,mul_inv_cancel_right]

theorem commute_iff (x y : E) : Commute x y ↔ D.pair (D.π x) (D.π y) = 1 := by
  rw [← D.independent (a := x) (b := y) rfl rfl,commutatorElement_eq_one_iff_mul_comm]
  rfl

theorem right (x y z : G) (hc : Commute (D.lift y) (D.pair x z)) :
    D.pair x (y*z) = D.pair x y * D.pair x z := by
  have h : D.π (D.lift y * D.lift z) = y*z := by rw [map_mul,D.over,D.over]
  rw [← D.independent (D.over x) h,commutatorElement_mul_right_eq_mul_conj]
  rw [mul_assoc _ (D.lift y),mul_assoc]
  change D.pair x y * MulAut.conj (D.lift y) (D.pair x z) = _
  rw [conj_fixed hc]

theorem left (x y z : G) (hc : Commute (D.lift x) (D.pair y z)) :
    D.pair (x*y) z = D.pair y z * D.pair x z := by
  rw [D.swap,D.right,D.swap z x,D.swap z y,mul_inv_rev,inv_inv,inv_inv]
  rw [D.swap z y]
  exact hc.inv_right

theorem shear {x y z g : G} (h : Commute x y) (hg : Commute g x)
    (hy : MulAut.conj g y = y*z) : D.pair x z = 1 := by
  have c := D.central_pair h
  have hh := D.transport (D.lift g) x y
  rw [D.over,conj_fixed hg,hy,conj_fixed (show Commute (D.lift g) (D.pair x y) from
    Subgroup.mem_center_iff.mp c _)] at hh
  rw [← D.independent (D.over x) (show D.π (D.lift y * D.lift z) = y*z by
    rw [map_mul,D.over,D.over]),commutatorElement_mul_right_eq_mul_conj] at hh
  rw [mul_assoc _ (D.lift y),mul_assoc] at hh
  change D.pair x y = D.pair x y * MulAut.conj (D.lift y) (D.pair x z) at hh
  exact (MulAut.conj (D.lift y)).injective (by rw [map_one]; exact (mul_left_cancel
    ((mul_one (D.pair x y)).trans hh)).symm)

end Extension

end GI.LogSquared.Classical.Polar
