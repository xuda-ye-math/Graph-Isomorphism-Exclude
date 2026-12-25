module

public import GIReduce.Abelian.Types.SparseFrame
public import GIReduce.Bound.Ordinary.Linked.Validate

@[expose] public section

/-!
# Checking the projected sparse table on the available top

The compatibility verifier protects against malformed local replies.
An exact reconstructed matrix always passes. All successful cells
retain the original bound on the number of generators.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    (x y : N.V) (W : Grid N s) {Q : Type} [Group Q]
    (D : Projection (listGroup s) Q) {m : ℕ} (R : Numbered d m Q)

def topGrid (i j : Row N s hs hn) : Tables.Answer Q :=
  (W ((number N s hs hn).symm i) ((number N s hs hn).symm j)).map
    (GeneratorCoset.project D.π)

def checkedTop : Option (Tables.Input Q) :=
  let T := topGrid N s hs hn W D
  let r := topAction N s hs hn D
  if h : Linked.validate R r T then some (Linked.checked R r T h) else none

theorem grid_short (hw : ∀ i j a, W i j = some a →
    a.generators.length ≤ Nat.card P * Nat.card P) (i j : Row N s hs hn)
    (z : GeneratorCoset Q) (hz : topGrid N s hs hn W D i j = some z) :
    z.generators.length ≤ Nat.card P * Nat.card P := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [GeneratorCoset.project,List.length_map]
  exact hw _ _ a ha

variable (he : Projection.Recovery.Exact N.action W x y)

include he in
theorem grid_exact (i j : Row N s hs hn) :
    Tables.entries (topGrid N s hs hn W D) i j =
      D.projected N.action x y ((number N s hs hn).symm i) ((number N s hs hn).symm j) := by
  rw [Tables.entries,topGrid,projected_solutions,he]
  rfl

include he in
theorem grid_valid :
    Linked.validate R (topAction N s hs hn D) (topGrid N s hs hn W D) = true := by
  apply (Linked.validate_iff _ _ _).mpr
  constructor
  · intro i j q hq
    rw [grid_exact N s hs hn x y W D he] at hq
    have hm := (D.compatible_top N.action x y).moves hq
    exact (congrArg (number N s hs hn) hm).trans ((number N s hs hn).apply_symm_apply j)
  · intro i i' j j' g k l hg hk hl
    rw [grid_exact N s hs hn x y W D he] at hg hk hl ⊢
    exact (D.compatible_top N.action x y).ternary hg hk hl

include he in
theorem checked_exact : ∃ I, checkedTop N s hs hn W D R = some I ∧
    I.solutions = D.top N.action '' D.seek N.action x y := by
  have hv := grid_valid N s hs hn x y W D R he
  refine ⟨Linked.checked R _ _ hv,?_,?_⟩
  · simp only [checkedTop,dite_eq_left hv]
  simp only [Tables.Input.solutions,Linked.checked]
  refine Eq.trans (reindex (number N s hs hn) (topAction N s hs hn D) (D.labels N.action)
    (Tables.entries (topGrid N s hs hn W D)) (D.projected N.action x y)
    (fun i q => ?_)) (D.projection_eq N.action x y).symm
  rw [grid_exact N s hs hn x y W D he,topAction,Equiv.symm_apply_apply]

end GI.Vector.Affine.Frame.Types
