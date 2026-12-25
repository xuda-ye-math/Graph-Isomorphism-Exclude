module

public import GIReduce.Bound.LogSquared.Affine.Raw

@[expose] public section

/-!
# Paying for both branches after an adaptive cut

The lower branch runs only after checking the upper reply.
Its charge is bounded uniformly over all surviving replies.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Raw
open GI.Vector.Affine GI.Vector.Affine.Large GI.Faithful.Inflated
variable {p d s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d}

variable (x : Job N) (C : N.Cut) (f : Service M 0 s)

theorem follow (L : Plan.Next x C M 0 s 8) (r : C.upper.Clipped)
    (ih : ∀ a hl hv, (L a hl hv).tree.localCost f + unitCost d s ≤
      funds d s C.lower.dimension) :
    (Plan.follow x C L r).localCost f + unitCost d s ≤ funds d s C.lower.dimension := by
  unfold Plan.follow
  split
  · exact (Nat.add_le_add_right (Nat.zero_le _) _).trans (double _)
  split
  · rw [Query.localCost_bind,Query.localCost,Nat.add_zero]
    exact ih _ _ _
  · exact (Nat.add_le_add_right (Nat.zero_le _) _).trans (double _)

variable [DecidableEq P]

theorem cost {N : Frame.{0,0} p P d} (x : Job N) (h : N.Bounds s) (u : M.Source N) :
    (build (Two.solver d) (Two.priced d (a := 8) le_rfl) x h u).tree.localCost f +
      unitCost d s ≤ funds d s N.dimension := by
  rw [build.eq_1]
  split
  · exact small x h f _
  dsimp only
  split
  · simp only [Plan.submit,Query.localCost,Nat.add_zero]
    exact (Nat.add_le_add_right (node_bound h) _).trans (double _)
  · rename_i D _
    simp only [Plan.join,Query.localCost,Query.localCost_bind]
    rw [← add D]
    have hu := cost (x.quotient D) (h.upper D) (u.upper D)
    let L : Plan.Next x D M 0 s 8 := fun a hl hv =>
      build (Two.solver d) (Two.priced d (a := 8) le_rfl)
        (x.checkedResidual D a hv) (h.lower D a.generators hl) (u.lower D a.generators)
    let U := build (Two.solver d) (Two.priced d (a := 8) le_rfl)
      (x.quotient D) (h.upper D) (u.upper D)
    have hl := follow x D f L (U.tree.run f) (fun a hh hv =>
      cost (x.checkedResidual D a hv) (h.lower D a.generators hh) (u.lower D a.generators))
    change node N s + (U.tree.localCost f + (Plan.follow x D L (U.tree.run f)).localCost f)
      + unitCost d s ≤ _
    have hn := node_bound h
    change U.tree.localCost f + _ ≤ _ at hu
    omega
termination_by N.dimension
decreasing_by
  all_goals
    rename_i C _ _
    first | exact C.upper_lt | exact C.lower_lt

end GI.LogSquared.Affine.Raw
end
