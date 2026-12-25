module

public import GIMachine.Quartic.Affine.Principal.Width
public import GIMachine.Enumeration.Affine.Descent.Bounds
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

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

theorem space_bound_enumeration : space z.M z.m ≤ z.enumerationCap ^ 15 := by
  have h := z.enumerationTwo
  have hg := (le_max_left _ _).trans z.width_bound_enumeration
  have ht := (le_max_right _ _).trans z.width_bound_enumeration
  have hs := z.h.gens.trans (Nat.pow_le_pow_left z.enumerationLarge 12)
  have hp := Size.one ((Nat.le_succ _).trans z.prime_bound_enumeration)
  exact Size.plus h (Size.plus h (Size.plus h (Size.plus h (Size.plus h
    (Size.plus h hp z.degree_bound_enumeration) hg) ht) hs)
    (Size.mul z.degree_bound_enumeration z.degree_bound_enumeration)) (Size.one h)

theorem restriction_bound_enumeration (r : z.M.Restriction) :
    (record z.u r).length ≤ z.enumerationCap ^ (15*17) := by
  rw [pow_mul]
  exact (record_bound z.u z.view r).trans (Nat.pow_le_pow_left (space_bound_enumeration z) 17)

theorem generator_bound_enumeration (K : z.M.NormalNode) :
    (gens z.u K).length ≤ z.enumerationCap ^ 27 := by
  have hk := K.short.trans_eq (congrArg (· ^ 2) z.view.size)
  rw [pow_two] at hk
  have hl : (K.gens.map z.u).length ≤ z.enumerationCap ^ 12 := by
    rw [List.length_map]
    exact hk.trans (Size.mul z.degree_bound_enumeration z.degree_bound_enumeration)
  apply Size.list (Codec.permutation z.m) (K.gens.map z.u) z.enumerationTwo hl (by decide : 1 ≤ 14)
  intro g _
  rw [show 14 = 7*2 by decide,pow_mul]
  exact Size.permutation z.size_bound_enumeration g

theorem count_bound_enumeration : 2*z.M.dimension^2 ≤ z.enumerationCap ^ 13 := by
  have h := Nat.pow_le_pow_left (z.M.dimension_le_width.trans z.width_bound_enumeration) 2
  rw [← pow_mul] at h
  exact Size.mul (Size.one z.enumerationTwo) h

theorem stack_length_enumeration {c : ℕ}
    (ha : ∀ (K : z.M.NormalNode) (A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)),
      (advanceCode z.u A).length ≤ z.enumerationCap ^ c)
    {K : z.M.NormalNode} (s : Trail z.M a (z.d+2+Nat.clog 2 z.N) K) :
    (s.word z.u).length ≤ 1 + s.depth * z.enumerationCap ^ (c+3) := by
  induction s with
  | empty => simp [Trail.word,Trail.depth]
  | push s A ih =>
    have h := frame_bound z.enumerationTwo (ha _ A)
    have hu := Size.add z.enumerationTwo h (Nat.one_le_pow _ _ ((by decide : 0 < 2).trans_le z.enumerationTwo))
    change (Driver.frame (advanceCode z.u A)).length + 1 ≤ z.enumerationCap ^ (c+3) at hu
    rw [Trail.word,Trail.depth,List.length_cons,List.length_append,Nat.succ_mul]
    omega

theorem stack_bound_enumeration {c : ℕ}
    (ha : ∀ (K : z.M.NormalNode) (A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)),
      (advanceCode z.u A).length ≤ z.enumerationCap ^ c)
    {K : z.M.NormalNode} (s : Trail z.M a (z.d+2+Nat.clog 2 z.N) K)
    (hs : s.depth ≤ 2*z.M.dimension^2) :
    (s.word z.u).length ≤ z.enumerationCap ^ (13+(c+3)+1) :=
  (stack_length_enumeration z ha s).trans (Size.add z.enumerationTwo
    (Nat.one_le_pow _ _ ((by decide : 0 < 2).trans_le z.enumerationTwo))
    (Size.mul (hs.trans (count_bound_enumeration z)) le_rfl))

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
