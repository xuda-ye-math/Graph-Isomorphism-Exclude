module

public import GIReduce.LogSquared.Positions.BlockMotionPresentation
public import GIReduce.LogSquared.Positions.BlockProjective

@[expose] public section

/-!
# The full preimage of the center stabilizer gives a scalar-fixing matrix twist
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

namespace Presentation
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {σ : G → A ≃+* A} {N : Subgroup G} [N.Normal]
variable (P : Presentation p σ N) (i : Fin P.n)

abbrev localGroup := upstairs P.D i (QuotientGroup.mk' N)
abbrev square := Arrays (P.D.K i) (P.d i) (P.d i)

theorem locked (g : P.localGroup i) :
    ∃ h : P.D.W.act i (QuotientGroup.mk' N g.val) = i,
      P.D.arrow i i (QuotientGroup.mk' N g.val) h = AlgEquiv.refl := g.property

def localMove (g : P.localGroup i) : P.square i ≃+* P.square i :=
  P.move i i g.val (P.locked i g).choose

theorem localMove_scalar (g : P.localGroup i) (a : P.D.K i) :
    P.localMove i g (Matrix.scalar _ a) = Matrix.scalar _ a := by
  unfold localMove
  rw [P.scalar,(P.locked i g).choose_spec]
  rfl

def rightTwist (g : P.localGroup i) : P.square i ≃+* P.square i where
  toFun M := (P.localMove i g M.transpose).transpose
  invFun M := ((P.localMove i g).symm M.transpose).transpose
  left_inv M := by simp
  right_inv M := by simp
  map_add' M B := by rw [Matrix.transpose_add,map_add,Matrix.transpose_add]
  map_mul' M B := by rw [Matrix.transpose_mul,map_mul,Matrix.transpose_mul]

theorem right_scalar (g : P.localGroup i) (a : P.D.K i) :
    P.rightTwist i g (Matrix.scalar _ a) = Matrix.scalar _ a := by
  change (P.localMove i g (Matrix.scalar _ a).transpose).transpose = _
  rw [Matrix.scalar_apply,Matrix.diagonal_transpose,← Matrix.scalar_apply,P.localMove_scalar,
    Matrix.scalar_apply,Matrix.diagonal_transpose]

def coefficient (a : A) : P.square i := (project P.chart a i).transpose

theorem coefficient_onto : Function.Surjective (P.coefficient i) := by
  intro M
  obtain ⟨x,hx⟩ := project_surjective P.chart (Pi.single i M.transpose)
  refine ⟨x,?_⟩
  rw [coefficient,hx,Pi.single_eq_same,Matrix.transpose_transpose]

theorem right_apply (g : P.localGroup i) (a : A) :
    P.rightTwist i g (P.coefficient i a) = P.coefficient i (σ g.val a) := by
  change (P.move i i g.val (P.locked i g).choose ((project P.chart a i).transpose.transpose)).transpose = _
  rw [Matrix.transpose_transpose,P.image]
  rfl

end Presentation

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

