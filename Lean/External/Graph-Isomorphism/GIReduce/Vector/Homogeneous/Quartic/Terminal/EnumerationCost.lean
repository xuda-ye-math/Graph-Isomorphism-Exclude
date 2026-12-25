module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Enumerate
public import GIReduce.Algebra.Finite.Cost.Power.Permutation

@[expose] public section

/-!
# Charging all small-index branches

The transversal bound counts permutation operations using the actual
subgroup membership routine. Every representative is charged for
one full affine solve, whether it succeeds or fails.
-/

namespace GI.Vector.Homogeneous.Relative.Enumerate

open GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Position.Batches
open GI.FiniteAlgebra.PermutationProgram GI.FiniteAlgebra.Dispatch.Cost.Power
open GI.Tables

set_option exponentiation.threshold 32768

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (l : List N.G) (hs : Group.IsSolvable (N.restrict l).action.left.range)
    (y : N.VectorPair)

def traversal (N : GI.Vector.Affine.Frame.{0,0} p P d) (l : List N.G) :=
  transversalUnits N.gens.length (index N l)
    (memberUnits (Fintype.card P) N.points.length l.length)

theorem traverse :
    Computes N.π (transversal (member N.points l) N.gens (index N l))
      (reps N l) (traversal N l) :=
  transversal_spec _ N.π _ _ (Sift.fastMember_correct N.π N.faithful N.points N.full l)
    (member_spec N.π N.points le_rfl l le_rfl) N.gens le_rfl _ le_rfl

variable (hn : N.Bounds n) (hl : l.length ≤ n^12) (hi : index N l ≤ n^12) (hd : d ≤ n)

include hn hl hi in
theorem traversal_bound : traversal N l ≤ n^4096 := by
  let B : Base := ⟨n,hn.large⟩
  let _ : Bound B (Fintype.card P) 6 := ⟨hn.degree⟩
  let _ : Bound B N.points.length 6 := ⟨hn.points⟩
  let _ : Bound B N.gens.length 12 := ⟨hn.gens⟩
  let _ : Bound B l.length 12 := ⟨hl⟩
  let _ : Bound B (index N l) 12 := ⟨hi⟩
  have h := (inferInstance : Bound B (transversalUnits N.gens.length (index N l)
    (memberUnits (Fintype.card P) N.points.length l.length)) _).bound
  exact Size.up (base_two B) h (by decide)

omit [DecidableEq P] in
include hn hl in
theorem restricted : (N.restrict l).Bounds n := by
  refine ⟨hn.large,hn.characteristic,hn.degree,hn.width,hn.points,?_⟩
  change (asMembers _ l rfl).length ≤ n^12
  rw [asMembers,List.length_map,List.length_attach]
  exact hl

def checks (xs : List N.G) := (xs.map fun g => Direct.units hs (shift l y g)).sum

include hn hl hd in
theorem checks_bound (xs : List N.G) : checks l hs y xs ≤ xs.length * n^26715 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons g xs ih =>
    rw [checks,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (Direct.units_le hs _ (restricted l hn hl) hd)

def units := traversal N l + checks l hs y (reps N l)

include hn hl hi hd in
theorem units_bound : units l hs y ≤ n^32768 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  have h₁ := (covers l).1.trans hi
  exact Size.up h₂ (Size.plus h₂ (traversal_bound l hn hl hi)
    ((checks_bound l hs y hn hl hd _).trans (Size.mul h₁ (le_refl _)))) (by decide)

end GI.Vector.Homogeneous.Relative.Enumerate
