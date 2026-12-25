module

public import Isomorphism.Quartic.Affine.Digit.Budget
public import GIMachine.SingleExponential.Affine.Descent.Bounds
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIMachine.SingleExponential.Affine.Principal.Width
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Uniform space for the forward digit loop
-/

noncomputable section

set_option exponentiation.threshold 260

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open GI.Tables GI.RAM.Quartic

variable {i : ℕ}

namespace Case

variable (z : Case i)

theorem row_size_singleExponential (v : z.M.V) :
    (Elimination.row z.M.coords.tests v).length ≤ z.singleExponentialCap ^ 18 := by
  have hp := Size.up z.singleExponentialTwo (Size.one ((Nat.le_succ _).trans z.prime_bound_singleExponential))
    (by decide : 1 ≤ 6)
  have hw := (le_max_right _ _).trans z.width_bound_singleExponential
  have h := row_bound z.M.coords
    (z.singleExponentialTwo.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)) hp hw v
  rw [← pow_mul] at h
  exact h

theorem gen_size_singleExponential (l : List z.M.G) (hl : l.length ≤ Fintype.card z.P ^ 2) :
    ((Codec.permutation z.m).list.put (l.map z.u)).length ≤ z.singleExponentialCap ^ 27 := by
  rw [z.view.size,pow_two] at hl
  have h : (l.map z.u).length ≤ z.singleExponentialCap ^ 12 := by
    rw [List.length_map]
    exact hl.trans (Size.mul z.degree_bound_singleExponential z.degree_bound_singleExponential)
  apply Size.list (Codec.permutation z.m) (l.map z.u) z.singleExponentialTwo h (by decide : 1 ≤ 14)
  intro g _
  rw [show 14 = 7*2 by decide,pow_mul]
  exact Size.permutation z.size_bound_singleExponential g

theorem argument_size_singleExponential : z.argument.length ≤ z.singleExponentialCap ^ 258 := by
  have ht := z.singleExponentialTwo
  have hu := Principal.Collect.restriction_bound_singleExponential z.toLeaf z.r
  simp only [argument,List.length_append]
  exact Size.plus ht (frame_bound ht hu)
    (Size.plus ht (frame_bound ht (z.row_size_singleExponential z.v))
    (Size.plus ht (frame_bound ht (z.row_size_singleExponential z.T.target))
    (Size.plus ht (frame_bound ht (z.gen_size_singleExponential _ z.short)) z.input_bound_singleExponential)))

theorem live_size_singleExponential (q : z.M.G) : (z.live q).length ≤ z.singleExponentialCap ^ 259 := by
  rw [live,List.length_append]
  exact Size.plus z.singleExponentialTwo (frame_bound z.singleExponentialTwo (z.perm_bound_singleExponential q)) z.argument_size_singleExponential

theorem found_size_singleExponential (l : List z.M.G) (hl : l.length ≤ Fintype.card z.P ^ 2) (q : z.M.G) :
    (false :: Solvable.reply z.u (some ⟨l,q⟩)).length ≤ z.singleExponentialCap ^ 260 := by
  change (false :: true :: ((Codec.permutation z.m).list.put (l.map z.u) ++
    (Codec.permutation z.m).put (z.u q))).length ≤ _
  rw [List.length_cons,List.length_cons,List.length_append]
  have h := Size.plus z.singleExponentialTwo (z.gen_size_singleExponential l hl) (z.perm_bound_singleExponential q)
  have h1 : 1 ≤ z.singleExponentialCap ^ 1 := Size.one ((by decide : 1 ≤ 2).trans z.singleExponentialTwo)
  exact Size.up z.singleExponentialTwo (Size.plus z.singleExponentialTwo (Size.plus z.singleExponentialTwo h h1) h1) (by decide)

end Case

namespace Cursor

theorem wire_bound_singleExponential {z : Case i} (c : Cursor z) : c.wire.length ≤ z.singleExponentialCap ^ 260 := by
  cases c with
  | failed => exact z.singleExponentialTwo.trans (Nat.le_self_pow (by decide) _)
  | found l sh q => exact z.found_size_singleExponential l sh q
  | active t sh q =>
    rw [wire,List.length_cons]
    exact Size.add z.singleExponentialTwo ((z.replace t sh).live_size_singleExponential q)
      (Nat.one_le_pow _ _ ((by decide : 0 < 2).trans_le z.singleExponentialTwo))

end Cursor

end GI.RAM.First.Quartic.Inflation.Affine.Digit
