module

public import Isomorphism.Quartic.Affine.Digit.Cursor
public import GIMachine.Quartic.Affine.Principal.Width

@[expose] public section

/-!
# Uniform space for the forward digit loop

All retained words are measured against the capacity of the initial
affine job. Restarting replaces the target and a compressed list, while
the restriction record and the affine chart remain fixed. No previous
list, previous target or prior comparison transcript occurs on the tape.
-/

noncomputable section

set_option exponentiation.threshold 260

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open GI.Tables GI.RAM.Quartic

variable {i : ℕ}

namespace Case

variable (z : Case i)

theorem row_size (v : z.M.V) :
    (Elimination.row z.M.coords.tests v).length ≤ z.cap ^ 18 := by
  have hp := Size.up z.two (Size.one ((Nat.le_succ _).trans z.prime_bound))
    (by decide : 1 ≤ 6)
  have hw := (le_max_right _ _).trans z.width_bound
  have h := row_bound z.M.coords
    (z.two.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)) hp hw v
  rw [← pow_mul] at h
  exact h

theorem gen_size (l : List z.M.G) (hl : l.length ≤ Fintype.card z.P ^ 2) :
    ((Codec.permutation z.m).list.put (l.map z.u)).length ≤ z.cap ^ 27 := by
  rw [z.view.size,pow_two] at hl
  have h : (l.map z.u).length ≤ z.cap ^ 12 := by
    rw [List.length_map]
    exact hl.trans (Size.mul z.degree_bound z.degree_bound)
  apply Size.list (Codec.permutation z.m) (l.map z.u) z.two h (by decide : 1 ≤ 14)
  intro g _
  rw [show 14 = 7*2 by decide,pow_mul]
  exact Size.permutation z.size_bound g

theorem argument_size : z.argument.length ≤ z.cap ^ 258 := by
  have ht := z.two
  have hu := Principal.Collect.restriction_bound z.toLeaf z.r
  simp only [argument,List.length_append]
  exact Size.plus ht (frame_bound ht hu)
    (Size.plus ht (frame_bound ht (z.row_size z.v))
    (Size.plus ht (frame_bound ht (z.row_size z.T.target))
    (Size.plus ht (frame_bound ht (z.gen_size _ z.short)) z.input_bound)))

theorem live_size (q : z.M.G) : (z.live q).length ≤ z.cap ^ 259 := by
  rw [live,List.length_append]
  exact Size.plus z.two (frame_bound z.two (z.perm_bound q)) z.argument_size

theorem found_size (l : List z.M.G) (hl : l.length ≤ Fintype.card z.P ^ 2) (q : z.M.G) :
    (false :: Solvable.reply z.u (some ⟨l,q⟩)).length ≤ z.cap ^ 260 := by
  change (false :: true :: ((Codec.permutation z.m).list.put (l.map z.u) ++
    (Codec.permutation z.m).put (z.u q))).length ≤ _
  rw [List.length_cons,List.length_cons,List.length_append]
  have h := Size.plus z.two (z.gen_size l hl) (z.perm_bound q)
  have h1 : 1 ≤ z.cap ^ 1 := Size.one ((by decide : 1 ≤ 2).trans z.two)
  exact Size.up z.two (Size.plus z.two (Size.plus z.two h h1) h1) (by decide)

end Case

namespace Cursor

theorem wire_bound {z : Case i} (c : Cursor z) : c.wire.length ≤ z.cap ^ 260 := by
  cases c with
  | failed => exact z.two.trans (Nat.le_self_pow (by decide) _)
  | found l sh q => exact z.found_size l sh q
  | active t sh q =>
    rw [wire,List.length_cons]
    exact Size.add z.two ((z.replace t sh).live_size q)
      (Nat.one_le_pow _ _ ((by decide : 0 < 2).trans_le z.two))

end Cursor

end GI.RAM.First.Quartic.Inflation.Affine.Digit

