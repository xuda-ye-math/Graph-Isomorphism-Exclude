module

public import Isomorphism.LogSquared.LeafRAM.Controller
public import Isomorphism.LogSquared.LeafRAM.Service

@[expose] public section

/-! # A single bit program for full vector transport at the leaf -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

/-- One fixed code and pair of exponents for each slot exponent. No
permutation source and no oracle for table matching enter the input. -/
def VectorTransport (k : ℕ) : Prop :=
  ∃ (p : Program) (a b : ℕ), ∀ t : Ticket k,
    ∃ z : t.x.N.Raw, t.q.Good z ∧ RunsIn p t.input (Solvable.reply t.x.act z)
      (LogSquaredBudget a b t.input.length t.x.d)

theorem vector_runs (k : ℕ) (build : RecoveryPlay.Renders)
    {l : ℕ} (S : Explicit.Wire.Service (l+1)) :
    Executes (fun t : Ticket k => t.x.d) (fun t => t.toCompare.packet)
      (fun t => (t.session S).output main c pol) := by
  let d := fun t : Ticket k => t.x.d
  let w := Ticket.work (k := k) main c pol
  have bound : Paid w d (fun t => (w t+2)^11) :=
    ((Paid.input _ _).add (Paid.const _ _ 2)).pow 11
  have price : Paid w d (Ticket.charge main c pol S) := ⟨S.a,13*S.b,fun _ => le_rfl⟩
  exact controller (N := Ticket.size) (W := w) (d := d) (P := S.code) (l := l)
    (body := fun t : Ticket k => t.toCompare.packet)
    (out := fun t => (t.session S).output main c pol)
    (log := Ticket.calls main c pol S)
    (fun x h => Session.render main c pol build (z := fun i => (x i).session S) h)
    (fun _ => le_rfl) (fun t => t.body_le.trans (t.before_le main c pol))
    (Ticket.paid main c pol build k) (Ticket.number_calls main c pol S k)
    bound price (fun t => (t.session S).questions main c pol)
    (fun t => t.children main c pol S)

theorem summarize {t : Ticket k} (z : t.x.N.Raw) (hz : t.q.Good z)
    {p : Program} {a b : ℕ} (run : RunsIn p t.input (Solvable.reply t.x.act z)
      (LogSquaredBudget a b t.input.length t.x.d)) :
    ∃ v : t.x.N.Raw, t.q.Good v ∧ RunsIn p t.input (Solvable.reply t.x.act v)
      (LogSquaredBudget a b t.input.length t.x.d) :=
  ⟨z,hz,run⟩

include main c pol in
theorem vectors (k : ℕ) (build : RecoveryPlay.Renders)
    {l : ℕ} (S : Explicit.Wire.Service (l+1)) : VectorTransport k := by
  obtain ⟨P,a,b,run⟩ := vector_runs main c pol k build S
  refine ⟨P,a,b,fun t => ?_⟩
  exact summarize (t := t) ((t.session S).corrected main c pol)
    ((t.session S).good main c pol) (p := P) (a := a) (b := b) (run t)

end GI.LogSquared.Wide.Wire.LeafPlay
end
