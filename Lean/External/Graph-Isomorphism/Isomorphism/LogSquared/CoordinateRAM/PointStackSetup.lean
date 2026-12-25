module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackBranch

@[expose] public section

/-! # Fix the installed field, basis and heavy comparison for the stored work -/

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

structure Setup (w : ProductWork u) where
  [prime : Fact a.p.Prime]
  [finite : Finite u.F]
  [decidable : DecidableEq u.F]
  [algebra : Algebra (ZMod a.p) u.F]
  n : ℕ
  e : ℕ
  basis : Basis (Fin n) u.F u.V
  field : Basis (Fin e) (ZMod a.p) u.F
  main : CFSG
  covers : CoverFacts
  polar : PolarFacts
  installed : w.solver = heavyService a.D d.layout u.model basis main covers polar u.left
  correction : d.correction = (a.installedPlan u.model d.layout main basis u.left u.right
    covers polar field).correction
  ticket : ∀ (l : Reached d) (t : l.Hit u) (i : Ticket a.D (a.D.context u.model) u.left l.k)
      (hi : i ∈ t.tickets),
    Solvable.reply t.deck.right (t.light i) =
      Solvable.reply l.outsideAct
        (weightedLight a.D d.layout a.s a.embedFixed l.k (a.D.context u.model) u.left u.right
          (GI.LogSquared.Positions.Mixed.Chart.ones a.D (a.D.context u.model) u.left)
          l.t.val l.j l.q t.start (a.D.pulled u.model).disjoint t.gens t.top i basis
          (GI.LogSquared.Positions.Mixed.Chart.initialList a.D d.layout a.s)
          (initial_generated a.D a.upper.subtype (a.D.presentation d.layout a.s).actual
            (a.D.presentation d.layout a.s).actual_top d.layout.slots) field
          (SpanField.extend field (GI.SingleExponential.installedSolver a.p)) hi).answer

namespace Setup
variable (s : Setup w) (l : Reached d) (g : l.Batch)

abbrev task : Task :=
  let _ := s.prime
  let _ := s.finite
  let _ := s.decidable
  let _ := s.algebra
  { K := u.F
    V := u.V
    S := HeavyProduct a.D
    n := s.n
    a := s.basis
    ρ := productAction a.D u.model
    cyclic := allRanks a.D d.layout u.model s.basis s.main s.covers s.polar
    U := l.initialSpace u
    W := l.requestAt u g
    xs := keptRows a.D d.layout a.s l.k (Reached.space u) u.left s.basis
    ys := targetRows a.D u.model d.layout a.s s.basis u.right l.t l.j (g.val * l.spanMove)
    source := (keptRows_spec a.D d.layout a.s l.k (Reached.space u) u.left s.basis).2.2
    target := (targetRows_spec a.D u.model d.layout a.s s.basis u.right l.t l.j
      (g.val * l.spanMove)).2
    degree := a.points.length
    act := l.productAct }

end Setup

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
