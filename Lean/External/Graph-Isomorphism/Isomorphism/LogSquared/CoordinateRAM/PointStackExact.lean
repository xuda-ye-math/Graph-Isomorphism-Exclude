module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackSetup

@[expose] public section

/-! # Link each concrete shifted product request to the two computed lists -/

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
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {u : Stored d} {w : ProductWork u}

namespace Setup
variable (s : Setup w) (l : Reached d) (g : l.Batch)

theorem word :
    (s.task l g).word =
      Solvable.reply l.productAct (l.productAt u w.solver g).answer := by
  let _ := s.prime
  let _ := s.finite
  let _ := s.decidable
  let _ := s.algebra
  refine Eq.trans ?_ (congrArg (fun f => Solvable.reply l.productAct
    (l.productAt u f g).answer) s.installed.symm)
  exact congrArg (Solvable.reply l.productAct)
    (rowService_exact a.D u.model d.layout a.s s.basis u.left u.right l.t l.k l.j
      (g.val * l.spanMove) (allRanks a.D d.layout u.model s.basis s.main s.covers s.polar))

def comparison (h : (s.task l g).same) :=
  let _ := s.prime
  let _ := s.finite
  let _ := s.algebra
  compareRows a.D d.layout u.model s.basis (s.task l g).first ((s.task l g).second h)
    s.main s.covers s.polar

theorem same (h : (s.task l g).same) :
    ((s.task l g).call h).answer = (s.comparison l g h).answer := rfl

end Setup

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
