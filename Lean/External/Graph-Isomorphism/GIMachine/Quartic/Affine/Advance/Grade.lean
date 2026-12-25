module

public import GIMachine.Quartic.Affine.Advance.Bundle
public import GIMachine.Quartic.Affine.Descent.Bounds
public import GIReduce.Vector.Affine.Induced.Windows
public import GIReduce.Bound.Inflation.Direct

@[expose] public section

/-!
# A single grade for every quotient and retained letter table

The logarithmic-square growth of the abelian-image cap is absorbed by
the inflated degree. The number of surviving letters is controlled by
the retention inequality on each packet and each intermediate step.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.Tables GI.Quartic.Inflation

namespace Grade

def exponent (i a : ℕ) := 50 + 64 * Price.unitPower a i

variable {i : ℕ} (z : Descent.Leaf i) (a : ℕ)

def base := z.cap ^ exponent i a

theorem parameters :
    (Inflated.scale z.d z.N).P ≤ z.cap ^ 64 :=
  (Inflated.parameter_bound z.hd ((by decide : 2 ≤ 16).trans z.h.large)).trans
    (Nat.pow_le_pow_left (ordinary_le z.hd i z.N) _)

theorem width : Frame.unitWidth z.d a z.M.dimension ≤ z.cap ^ (64 * Price.unitPower a i) := by
  rw [pow_mul]
  exact (Price.width (a := a) (Inflated.le z.d z.N) (Price.module_bound z.h)).trans
    (Nat.pow_le_pow_left (parameters z) _)

theorem dimension : z.M.dimension^2 ≤ z.cap^12 := by
  rw [show 12 = 6*2 by decide,pow_mul]
  exact Nat.pow_le_pow_left (z.M.dimension_le_width.trans z.width_bound) _

theorem degree (L : z.M.NormalNode) : z.M.action.slotDegree L.group ≤ z.cap^12 := by
  refine (z.M.action.slotDegree_le _).trans ?_
  rw [← z.M.dimension_eq]
  exact dimension z

theorem retained (L : z.M.NormalNode) {k n : ℕ}
    (hk : (z.d+2+Nat.clog 2 z.N)^k ≤ z.M.action.slotDegree L.group ^ 4)
    (hn : n ≤ k * z.d) : n + 1 ≤ base z a := by
  have ht : k ≤ z.cap^48 := by
    rw [show 48 = 12*4 by decide,pow_mul]
    exact Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (show 2 ≤ z.d+2+Nat.clog 2 z.N by omega) k).trans
        (hk.trans (Nat.pow_le_pow_left (degree z L) _)))
  have hd : z.d ≤ z.cap := (Nat.le_add_right _ 2).trans
    ((GI.Quartic.degree_le_request z.hd).trans
      ((GI.Quartic.request_le_work _).trans (parameter_le _ z.h.large)))
  apply Size.up z.two (Size.add z.two (hn.trans (Size.mul ht (Size.one hd)))
    (Nat.one_le_pow _ _ (by have := z.two; omega))) (by unfold exponent; omega)

theorem quotient (L : z.M.NormalNode) {k n : ℕ}
    (hk : 2^k ≤ z.M.action.slotDegree L.group)
    (hn : n ≤ k * Frame.unitWidth z.d a z.M.dimension) :
    n + 1 ≤ base z a := by
  have ht : k ≤ z.cap^12 := Nat.lt_two_pow_self.le.trans (hk.trans (degree z L))
  exact Size.up z.two (Size.add z.two (hn.trans (Size.mul ht (width z a)))
    (Nat.one_le_pow _ _ (by have := z.two; omega))) (by unfold exponent; omega)

theorem two : 2 ≤ base z a :=
  z.two.trans (Nat.le_self_pow (by unfold exponent; omega) _)

theorem source : z.m+1 ≤ base z a :=
  Size.up z.two z.size_bound (by unfold exponent; omega)

theorem ambient : z.M.gens.length ≤ base z a :=
  Size.up z.two (z.h.gens.trans (Nat.pow_le_pow_left z.large _)) (by unfold exponent; omega)

theorem short (K : z.M.NormalNode) : K.gens.length ≤ base z a := by
  refine K.short.trans ?_
  rw [z.view.size,pow_two]
  exact Size.up z.two (Size.mul z.degree_bound z.degree_bound) (by unfold exponent; omega)

end Grade
end GI.RAM.First.Quartic.Inflation.Affine.Principal
