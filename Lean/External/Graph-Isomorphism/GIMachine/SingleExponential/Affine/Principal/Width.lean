module

public import GIMachine.Quartic.Affine.Principal.Width
public import GIMachine.SingleExponential.Affine.Descent.Bounds
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Size bounds for records and pending frames
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace Collect

open GI.Vector.Affine.Frame
open Descent

open GI.Tables

variable {a i : ℕ} (z : Leaf i)

theorem space_bound_singleExponential : space z.M z.m ≤ z.singleExponentialCap ^ 15 := by
  have h := z.singleExponentialTwo
  have hg := (le_max_left _ _).trans z.width_bound_singleExponential
  have ht := (le_max_right _ _).trans z.width_bound_singleExponential
  have hs := z.h.gens.trans (Nat.pow_le_pow_left z.singleExponentialLarge 12)
  have hp := Size.one ((Nat.le_succ _).trans z.prime_bound_singleExponential)
  exact Size.plus h (Size.plus h (Size.plus h (Size.plus h (Size.plus h
    (Size.plus h hp z.degree_bound_singleExponential) hg) ht) hs)
    (Size.mul z.degree_bound_singleExponential z.degree_bound_singleExponential)) (Size.one h)

theorem restriction_bound_singleExponential (r : z.M.Restriction) :
    (record z.u r).length ≤ z.singleExponentialCap ^ (15*17) := by
  rw [pow_mul]
  exact (record_bound z.u z.view r).trans (Nat.pow_le_pow_left (space_bound_singleExponential z) 17)

theorem generator_bound_singleExponential (K : z.M.NormalNode) :
    (gens z.u K).length ≤ z.singleExponentialCap ^ 27 := by
  have hk := K.short.trans_eq (congrArg (· ^ 2) z.view.size)
  rw [pow_two] at hk
  have hl : (K.gens.map z.u).length ≤ z.singleExponentialCap ^ 12 := by
    rw [List.length_map]
    exact hk.trans (Size.mul z.degree_bound_singleExponential z.degree_bound_singleExponential)
  apply Size.list (Codec.permutation z.m) (K.gens.map z.u) z.singleExponentialTwo hl (by decide : 1 ≤ 14)
  intro g _
  rw [show 14 = 7*2 by decide,pow_mul]
  exact Size.permutation z.size_bound_singleExponential g

theorem count_bound_singleExponential : 2*z.M.dimension^2 ≤ z.singleExponentialCap ^ 13 := by
  have h := Nat.pow_le_pow_left (z.M.dimension_le_width.trans z.width_bound_singleExponential) 2
  rw [← pow_mul] at h
  exact Size.mul (Size.one z.singleExponentialTwo) h

theorem stack_length_singleExponential {c : ℕ}
    (ha : ∀ (K : z.M.NormalNode) (A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)),
      (advanceCode z.u A).length ≤ z.singleExponentialCap ^ c)
    {K : z.M.NormalNode} (s : Trail z.M a (z.d+2+Nat.clog 2 z.N) K) :
    (s.word z.u).length ≤ 1 + s.depth * z.singleExponentialCap ^ (c+3) := by
  induction s with
  | empty => simp [Trail.word,Trail.depth]
  | push s A ih =>
    have h := frame_bound z.singleExponentialTwo (ha _ A)
    have hu := Size.add z.singleExponentialTwo h (Nat.one_le_pow _ _ ((by decide : 0 < 2).trans_le z.singleExponentialTwo))
    change (Driver.frame (advanceCode z.u A)).length + 1 ≤ z.singleExponentialCap ^ (c+3) at hu
    rw [Trail.word,Trail.depth,List.length_cons,List.length_append,Nat.succ_mul]
    omega

theorem stack_bound_singleExponential {c : ℕ}
    (ha : ∀ (K : z.M.NormalNode) (A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)),
      (advanceCode z.u A).length ≤ z.singleExponentialCap ^ c)
    {K : z.M.NormalNode} (s : Trail z.M a (z.d+2+Nat.clog 2 z.N) K)
    (hs : s.depth ≤ 2*z.M.dimension^2) :
    (s.word z.u).length ≤ z.singleExponentialCap ^ (13+(c+3)+1) :=
  (stack_length_singleExponential z ha s).trans (Size.add z.singleExponentialTwo
    (Nat.one_le_pow _ _ ((by decide : 0 < 2).trans_le z.singleExponentialTwo))
    (Size.mul (hs.trans (count_bound_singleExponential z)) le_rfl))

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
