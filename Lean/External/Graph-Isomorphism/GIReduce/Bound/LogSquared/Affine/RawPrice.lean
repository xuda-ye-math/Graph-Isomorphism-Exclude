module

public import GIReduce.Bound.LogSquared.Affine.RawSeries

@[expose] public section

/-!
# One polynomial for the affine steps of a whole section

The count of simple leaves will be paid separately. This charge
covers only the construction of the raw stream of requests.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Raw
open GI.Faithful GI.Faithful.Layer GI.Faithful.Inflated
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {d : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}

def price (d n : ℕ) := n^4 + n^2 * singleCost d (n^13)

theorem single_mono {n m : ℕ} (h : n ≤ m) : singleCost d n ≤ singleCost d m := by
  unfold singleCost funds unitCost
  gcongr

theorem mono {n m : ℕ} (h : n ≤ m) : price d n ≤ price d m :=
  Nat.add_le_add (Nat.pow_le_pow_left h _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left h _) (single_mono (Nat.pow_le_pow_left h _)))

variable (F) (hd : 5 ≤ d) (z : (j.single hd).Pairs) (f : Replies F hd)

def pairs : TasksAt F hd (j.single hd).Pairs :=
  walk F.leftover_inside z F.leftover_full F.abelianSeries

theorem priced : (pairs F hd z).localCost f ≤ price d j.measure := by
  let s := F.abelianSeries
  apply (walk_cost F.leftover_inside z F.leftover_full s f).trans
  have hr := Series.round_bound (j := j) (hd := hd) s
  refine Nat.add_le_add (s.search.trans ?_) (Nat.mul_le_mul hr (single_mono (j.single_size hd)))
  rw [show 4 = 2+2 by decide,pow_add]
  exact Nat.mul_le_mul hr (F.leftover.rank_bound.trans (Nat.pow_le_pow_left j.degree_le_measure _))

end GI.LogSquared.Affine.Raw
end
