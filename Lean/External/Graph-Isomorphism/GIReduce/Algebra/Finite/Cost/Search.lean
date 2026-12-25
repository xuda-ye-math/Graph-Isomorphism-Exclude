module

public import GIReduce.Algebra.Finite.Cost.Width

@[expose] public section

/-!
# The computed decomposition always respects the list bounds

In the scalar search only the field case can return a commuting
restriction. It reuses the short scalar generator list. A nontrivial
derived section always restarts the search or extends the layer.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Module Solvable Subgroup
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
    {N : Frame p P} (hn : 0 < N.dimension)

theorem inspect_fits {α : Type*} (s : List N.G) [(listGroup s).Normal]
    (ha : N.action.Commuting (listGroup s)) (stop : N.Decision → α)
    (next : IsDomain (N.algebra (listGroup s)) → α)
    (good : α → Prop) (hs : ∀ q, Decision.fits N q → good (stop q))
    (hc : ∀ h, good (next h)) : good (N.inspectWith hn s ha stop next) := by
  have := N.algebra_commutes ha
  have := N.finite_algebra (listGroup s)
  have := N.dimension_pos_iff.mp hn
  let d := N.algebraData s
  let _ := d.decEq
  simp only [inspectWith]
  split
  · rename_i h
    have := (reducedTest_iff d).mp h
    let _ := labelType d
    split
    · exact hc _
    · rename_i hm
      have := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge hm)
      split
      · apply hs
        exact N.block_fits _ (labels d) _ _ ((labels_length d).trans (N.algebraData_lengths s).2.le)
      · apply hs
        exact (N.partSum_length _).trans (le_max_right _ _)
  · apply hs
    exact (common_lengths N.coords d).2.le.trans (le_max_left _ _)

namespace Stage

variable (X : N.Stage)

def Move.fits : X.Move → Prop
  | .done d => Decision.fits N d
  | .grow .. => True
  | .restart .. => True

theorem field_fits [IsDomain (N.algebra X.A)] :
    Move.fits X (X.onField hn) := by
  simp only [onField]
  split
  · exact X.lenA
  · simp only [onDerived]
    split
    · simp only [onSmallLayer,onChief]
      split <;> trivial
    · trivial

theorem step_fits : Move.fits X (X.step hn) := by
  have := X.normalA
  refine inspect_fits hn X.a X.commutes Move.done (fun _hd => X.onField hn)
    (Move.fits X) (fun _ h => h) ?_
  intro h
  exact X.field_fits hn

theorem run_fits : ∀ (k : ℕ) (Y : N.Stage) (h : Y.rank < k),
    Decision.fits N (run hn k Y h).decision
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | k+1, Y, h => by
    rw [run]
    have hs := Y.step_fits hn
    cases hstep : Y.step hn with
    | done d =>
      rw [hstep] at hs
      exact hs
    | grow Z he ht =>
      exact run_fits k Z (Nat.lt_of_lt_of_le (grow_lt he ht) (Nat.le_of_lt_succ h))
    | restart Z ht =>
      exact run_fits k Z (Nat.lt_of_lt_of_le (restart_lt ht) (Nat.le_of_lt_succ h))

end Stage

theorem search_fits : Decision.fits N (N.search hn).decision :=
  Stage.run_fits hn _ _ _

end GI.FiniteAlgebra.Dispatch.Frame
