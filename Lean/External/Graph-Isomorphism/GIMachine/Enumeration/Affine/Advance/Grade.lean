module

public import GIMachine.Quartic.Affine.Advance.Grade
public import GIMachine.Enumeration.Affine.Descent.Bounds
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# A single grade for every quotient and retained letter table
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.Tables GI.Enumeration.Inflation

namespace Grade

variable {i : ℕ} (z : Descent.Leaf i) (a : ℕ)

def enumerationBase := z.enumerationCap ^ exponent i a

theorem enumerationParameters :
    (Inflated.scale z.d z.N).P ≤ z.enumerationCap ^ 64 :=
  (Inflated.parameter_bound z.hd ((by decide : 2 ≤ 16).trans z.h.large)).trans
    (Nat.pow_le_pow_left (ordinary_le z.hd i z.N) _)

theorem enumerationWidth : Frame.unitWidth z.d a z.M.dimension ≤ z.enumerationCap ^ (64 * Price.unitPower a i) := by
  rw [pow_mul]
  exact (Price.width (a := a) (Inflated.le z.d z.N) (Price.module_bound z.h)).trans
    (Nat.pow_le_pow_left (enumerationParameters z) _)

theorem enumerationDimension : z.M.dimension^2 ≤ z.enumerationCap^12 := by
  rw [show 12 = 6*2 by decide,pow_mul]
  exact Nat.pow_le_pow_left (z.M.dimension_le_width.trans z.width_bound_enumeration) _

theorem enumerationDegree (L : z.M.NormalNode) : z.M.action.slotDegree L.group ≤ z.enumerationCap^12 := by
  refine (z.M.action.slotDegree_le _).trans ?_
  rw [← z.M.dimension_eq]
  exact enumerationDimension z

theorem enumerationRetained (L : z.M.NormalNode) {k n : ℕ}
    (hk : (z.d+2+Nat.clog 2 z.N)^k ≤ z.M.action.slotDegree L.group ^ 4)
    (hn : n ≤ k * z.d) : n + 1 ≤ enumerationBase z a := by
  have ht : k ≤ z.enumerationCap^48 := by
    rw [show 48 = 12*4 by decide,pow_mul]
    exact Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (show 2 ≤ z.d+2+Nat.clog 2 z.N by omega) k).trans
        (hk.trans (Nat.pow_le_pow_left (enumerationDegree z L) _)))
  have hd : z.d ≤ z.enumerationCap := (Nat.le_add_right _ 2).trans
    ((GI.Enumeration.degree_le_request z.d).trans
      ((GI.Enumeration.request_le_work z.hd).trans (parameter_le _ z.h.large)))
  apply Size.up z.enumerationTwo (Size.add z.enumerationTwo (hn.trans (Size.mul ht (Size.one hd)))
    (Nat.one_le_pow _ _ (by have := z.enumerationTwo; omega))) (by unfold exponent; omega)

theorem enumerationQuotient (L : z.M.NormalNode) {k n : ℕ}
    (hk : 2^k ≤ z.M.action.slotDegree L.group)
    (hn : n ≤ k * Frame.unitWidth z.d a z.M.dimension) :
    n + 1 ≤ enumerationBase z a := by
  have ht : k ≤ z.enumerationCap^12 := Nat.lt_two_pow_self.le.trans (hk.trans (enumerationDegree z L))
  exact Size.up z.enumerationTwo (Size.add z.enumerationTwo (hn.trans (Size.mul ht (enumerationWidth z a)))
    (Nat.one_le_pow _ _ (by have := z.enumerationTwo; omega))) (by unfold exponent; omega)

theorem enumerationTwo : 2 ≤ enumerationBase z a :=
  z.enumerationTwo.trans (Nat.le_self_pow (by unfold exponent; omega) _)

theorem enumerationSource : z.m+1 ≤ enumerationBase z a :=
  Size.up z.enumerationTwo z.size_bound_enumeration (by unfold exponent; omega)

theorem enumerationAmbient : z.M.gens.length ≤ enumerationBase z a :=
  Size.up z.enumerationTwo (z.h.gens.trans (Nat.pow_le_pow_left z.enumerationLarge _)) (by unfold exponent; omega)

theorem enumerationShort (K : z.M.NormalNode) : K.gens.length ≤ enumerationBase z a := by
  refine K.short.trans ?_
  rw [z.view.size,pow_two]
  exact Size.up z.enumerationTwo (Size.mul z.degree_bound_enumeration z.degree_bound_enumeration) (by unfold exponent; omega)

end Grade
end GI.RAM.First.Quartic.Inflation.Affine.Principal
