module

public import GIMachine.Quartic.Affine.Advance.Grade
public import GIMachine.SingleExponential.Affine.Descent.Bounds
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# A single grade for every quotient and retained letter table
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.Tables GI.SingleExponential.Inflation

namespace Grade

variable {i : ℕ} (z : Descent.Leaf i) (a : ℕ)

def singleExponentialBase := z.singleExponentialCap ^ exponent i a

theorem singleExponentialParameters :
    (Inflated.scale z.d z.N).P ≤ z.singleExponentialCap ^ 64 :=
  GI.SingleExponential.Inflation.request_bound z.hd z.h.large

theorem singleExponentialWidth : Frame.unitWidth z.d a z.M.dimension ≤ z.singleExponentialCap ^ (64 * Price.unitPower a i) := by
  rw [pow_mul]
  exact (Price.width (a := a) (Inflated.le z.d z.N) (Price.module_bound z.h)).trans
    (Nat.pow_le_pow_left (singleExponentialParameters z) _)

theorem singleExponentialDimension : z.M.dimension^2 ≤ z.singleExponentialCap^12 := by
  rw [show 12 = 6*2 by decide,pow_mul]
  exact Nat.pow_le_pow_left (z.M.dimension_le_width.trans z.width_bound_singleExponential) _

theorem singleExponentialDegree (L : z.M.NormalNode) : z.M.action.slotDegree L.group ≤ z.singleExponentialCap^12 := by
  refine (z.M.action.slotDegree_le _).trans ?_
  rw [← z.M.dimension_eq]
  exact singleExponentialDimension z

theorem singleExponentialRetained (L : z.M.NormalNode) {k n : ℕ}
    (hk : (z.d+2+Nat.clog 2 z.N)^k ≤ z.M.action.slotDegree L.group ^ 4)
    (hn : n ≤ k * z.d) : n + 1 ≤ singleExponentialBase z a := by
  have ht : k ≤ z.singleExponentialCap^48 := by
    rw [show 48 = 12*4 by decide,pow_mul]
    exact Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (show 2 ≤ z.d+2+Nat.clog 2 z.N by omega) k).trans
        (hk.trans (Nat.pow_le_pow_left (singleExponentialDegree z L) _)))
  have hd : z.d ≤ z.singleExponentialCap := (Nat.le_add_right _ 2).trans
    ((GI.SingleExponential.degree_le_work z.hd).trans (parameter_le _ z.h.large))
  apply Size.up z.singleExponentialTwo (Size.add z.singleExponentialTwo (hn.trans (Size.mul ht (Size.one hd)))
    (Nat.one_le_pow _ _ (by have := z.singleExponentialTwo; omega))) (by unfold exponent; omega)

theorem singleExponentialQuotient (L : z.M.NormalNode) {k n : ℕ}
    (hk : 2^k ≤ z.M.action.slotDegree L.group)
    (hn : n ≤ k * Frame.unitWidth z.d a z.M.dimension) :
    n + 1 ≤ singleExponentialBase z a := by
  have ht : k ≤ z.singleExponentialCap^12 := Nat.lt_two_pow_self.le.trans (hk.trans (singleExponentialDegree z L))
  exact Size.up z.singleExponentialTwo (Size.add z.singleExponentialTwo (hn.trans (Size.mul ht (singleExponentialWidth z a)))
    (Nat.one_le_pow _ _ (by have := z.singleExponentialTwo; omega))) (by unfold exponent; omega)

theorem singleExponentialTwo : 2 ≤ singleExponentialBase z a :=
  z.singleExponentialTwo.trans (Nat.le_self_pow (by unfold exponent; omega) _)

theorem singleExponentialSource : z.m+1 ≤ singleExponentialBase z a :=
  Size.up z.singleExponentialTwo z.size_bound_singleExponential (by unfold exponent; omega)

theorem singleExponentialAmbient : z.M.gens.length ≤ singleExponentialBase z a :=
  Size.up z.singleExponentialTwo (z.h.gens.trans (Nat.pow_le_pow_left z.singleExponentialLarge _)) (by unfold exponent; omega)

theorem singleExponentialShort (K : z.M.NormalNode) : K.gens.length ≤ singleExponentialBase z a := by
  refine K.short.trans ?_
  rw [z.view.size,pow_two]
  exact Size.up z.singleExponentialTwo (Size.mul z.degree_bound_singleExponential z.degree_bound_singleExponential) (by unfold exponent; omega)

end Grade
end GI.RAM.First.Quartic.Inflation.Affine.Principal
