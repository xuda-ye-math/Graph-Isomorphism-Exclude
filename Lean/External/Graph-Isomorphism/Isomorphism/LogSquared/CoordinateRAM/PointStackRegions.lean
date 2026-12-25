module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackRows
public import Isomorphism.LogSquared.CoordinateRAM.PointElimInverse

@[expose] public section

/-! # Select both complementary generator lists before applying the inverse shift -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan GI.FiniteAlgebra.ExtensionRows
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r} (l : Reached d)

def leftGens :=
  let p := a.D.presentation d.layout a.s
  a.D.lifted.independent p.domain p.positions p.ambient (region l.k.val)

def rightGens :=
  let p := a.D.presentation d.layout a.s
  a.D.lifted.independent p.domain p.positions p.ambient
    ((GI.Position.Batches.subsets a.D.lifted.action).act (region l.j.val) l.t.val)

variable {u : Stored d} {w : ProductWork u} (s : Setup w)

theorem source_rows (g : l.Batch) :
    let _ := s.decidable
    (s.task l g).xs =
      (Reached.space u).spanRows s.basis (leftGens l) u.left := by
  rfl

theorem target_rows (g : l.Batch) :
    let _ := s.decidable
    (s.task l g).ys =
      ((Reached.space u).spanRows s.basis (rightGens l) u.right).map
        ((Reached.space u).move (g.val * l.spanMove) 1).symm.toLinearMap := by
  rfl

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
