module

public import GIReduce.LogSquared.Positions.BlockApprox

@[expose] public section

/-!
# The input to a single aligned grade, independent of the choice of matrix coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module Discrepancy FrameTree.Levels Coupling
variable {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]

structure Layer (A k G : Type) [Ring A] [Field k] [Algebra k A] [Group G] where
  W : Type
  [add : AddCommGroup W]
  [alg : Module A W]
  [base : Module k W]
  [tower : IsScalarTower k A W]
  [finite : FiniteDimensional k W]
  action : Cover A k G W
  band : Submodule A W
  left : Submodule A W
  right : Submodule A W
  point : W
  target : W
  stable : action.Stable band
  killed : Ring.jacobson A • band = ⊥
  aligned : left ⊔ band = ⊤
  aligned' : right ⊔ band = ⊤
  cyclic : left = Submodule.span A {point}
  cyclic' : right = Submodule.span A {target}

attribute [instance] Layer.add Layer.alg Layer.base Layer.tower Layer.finite

namespace Layer
variable (p : Layer A k G)

def labels : Set G := {g | p.action.move p.left g = p.right}
def width := finrank k p.band
def room := finrank k p.W

theorem width_le : p.width ≤ p.room := (p.band.restrictScalars k).finrank_le

abbrev slices := (p.action.quotient (C := cut p.band) (p.action.stable_cut p.stable)).spaces

end Layer

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

