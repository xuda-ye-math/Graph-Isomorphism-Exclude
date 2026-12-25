module

public import GITheory.Bound.Enumeration.LocalFactor
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Enumeration

@[expose] public section

/-!
# Nonprincipal orbits on a simple image

The local action factors through automorphisms of a *perfect simple*
section. The classification estimate for this section gives a bound at
the enumeration scale. An arbitrary subgroup of the symmetric group is
not used in this estimate.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.Tables.Bounded GI.Enumeration

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0} p P d} {x : Job M} (w : x.Seed) (i : w.Index)
    (main : GI.CFSG.Factors) (hs : M.action.Simple) (hn : ¬ Principal M.action x.f)

include main hs hn

theorem enumeration_image :
    Nat.card (w.localAction i).toPerm.range ≤ workScale d ^ 20282 :=
  (w.local_bound i hs hn).trans (Local.factor_automorphisms main (w.embeds_image i))

/-- The smaller cutoff produces the exact list in the existing table.
No equality up to a different choice of transversal is needed. -/
theorem enumeration_row :
    letI := w.componentEq i
    representatives (w.localAction i) 0 (w.localGens i) (workScale d ^ 20282) =
      some (w.directRow hs hn i).words := by
  let := w.componentEq i
  have old : representatives (w.localAction i) 0 (w.localGens i) (GI.Quartic.workScale d) =
      some (w.directRow hs hn i).words := by
    unfold directRow
    exact (Option.some_get _).symm
  cases h : representatives (w.localAction i) 0 (w.localGens i) (workScale d ^ 20282) with
  | none => exact False.elim ((Orbit.overflow _ _ _ h).not_ge (w.enumeration_image i main hs hn))
  | some l => exact congrArg some (representatives_unique h old)

theorem enumeration_length :
    (w.directRow hs hn i).words.length ≤ workScale d ^ 20282 := by
  let := w.componentEq i
  exact (representatives_valid (w.enumeration_row i main hs hn)).1

end GI.Vector.Affine.Job.Seed
