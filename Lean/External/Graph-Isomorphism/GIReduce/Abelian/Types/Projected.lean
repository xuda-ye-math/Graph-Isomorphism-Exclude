module

public import GIReduce.Abelian.Types.Matrix
public import GITheory.Abelian.Types.Product

@[expose] public section

/-!
# The task on the available top

Each cell of the principal comparison matrix is projected with the
given homomorphism. The table solution on the top equals the projection
of all independent solutions.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
variable [DecidableEq P] (A : Service N s hs hn) (x y : N.V)

variable {Q : Type} [Group Q] (D : Projection (listGroup s) Q)

def topAction : RightAction Q (Row N s hs hn) where
  act i q := number N s hs hn ((D.labels N.action).act ((number N s hs hn).symm i) q)
  act_one i := by rw [RightAction.act_one,Equiv.apply_symm_apply]
  act_mul i g h := by rw [RightAction.act_mul,Equiv.symm_apply_apply]

def projected (i j : Row N s hs hn) : Tables.Answer Q :=
  (entry N s hs hn A x y i j).map (GeneratorCoset.project D.π)

theorem projected_short (i j : Row N s hs hn) {u : GeneratorCoset Q}
    (hu : projected N s hs hn A x y D i j = some u) :
    u.generators.length ≤ Nat.card P * Nat.card P := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [GeneratorCoset.project,List.length_map]
  exact entry_short N s hs hn A x y i j ha

variable (h : ∀ a b, Correct N s hs hn A x y a b)

include h in
theorem projected_eq (i j : Row N s hs hn) :
    Tables.entries (projected N s hs hn A x y D) i j =
      D.projected N.action x y ((number N s hs hn).symm i) ((number N s hs hn).symm j) := by
  rw [Tables.entries,projected,GI.Faithful.projected_solutions]
  exact congrArg (Set.image D.π) (entry_exact N s hs hn A x y h i j)

include h in
theorem projected_compatible :
    Compatible (topAction N s hs hn D) (Tables.entries (projected N s hs hn A x y D)) := by
  constructor
  · intro i j q hq
    rw [projected_eq N s hs hn A x y D h] at hq
    have he := (D.compatible_top N.action x y).moves hq
    exact (congrArg (number N s hs hn) he).trans ((number N s hs hn).apply_symm_apply j)
  · intro i i' j j' g k l hg hk hl
    rw [projected_eq N s hs hn A x y D h] at hg hk hl ⊢
    exact (D.compatible_top N.action x y).ternary hg hk hl

def topInput : Tables.Input Q where
  rows := (roster N s hs hn).length
  action := topAction N s hs hn D
  cell := projected N s hs hn A x y D
  compatible := projected_compatible N s hs hn A x y D h

theorem top_solutions : (topInput N s hs hn A x y D h).solutions =
    D.top N.action '' D.seek N.action x y := by
  simp only [Tables.Input.solutions,topInput]
  refine Eq.trans (reindex (number N s hs hn) (topAction N s hs hn D) (D.labels N.action)
    (Tables.entries (projected N s hs hn A x y D)) (D.projected N.action x y)
    (fun i q => ?_)) (D.projection_eq N.action x y).symm
  rw [projected_eq N s hs hn A x y D h,topAction,Equiv.symm_apply_apply]

end GI.Vector.Affine.Frame.Types
