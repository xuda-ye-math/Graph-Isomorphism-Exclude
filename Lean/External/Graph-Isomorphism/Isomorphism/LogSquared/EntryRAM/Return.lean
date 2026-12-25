module

public import Isomorphism.LogSquared.EntryRAM.Columns

@[expose] public section

/-! # The accepted submission of the principal grid -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.RelativeEntry

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.RAM.First.Quartic.Inflation GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Vector.Homogeneous.Relative
open GI.LogSquared.Feedback GI.Tables GI.Tables.Fixed
open GI.LogSquared.Wide.Wire.Payload GI.LogSquared.Wide.Wire.RelativeRun
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : ℕ}
variable {main : GI.CFSG} {r : Rates}

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.Bound GI.Faithful.Ordinary.Frame.Mixed GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.ProjectedPlay (PairStage PairData Runs)

open GI.LogSquared.Models GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.FiniteAlgebra.Transport
open GI.LogSquared.CentralRAM
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Quartic.Inflation.Affine.Principal (Recorded)

theorem paid_bind {X Y : Type} (a : Sweep.Port) (c : ℕ)
    (p : a.Program X) (k : X → a.Program Y) (q : a.Program Y) (h : k (a.output p) = q) :
    a.log (.charge c (p.bind k)) = a.log p ++ a.log q ∧
    a.output (.charge c (p.bind k)) = a.output q := by
  subst q
  constructor
  · exact a.log_bind p k
  · exact Query.run_bind _ _ _

namespace SurveyJob
variable (b : SurveyJob e r) (main : GI.CFSG) (q : b.M.VectorPair)

abbrev submit := TerminalEntry.submit (b.p.tables main) b.den b.b.i b.b.bounds b.grid (b.Y main)
abbrev sent := (b.p.tables main b.b.i b.b.bounds (b.table main q)
  (b.visible main q) (b.fits main q)).body

theorem submit_eq : b.submit main (b.sheet main q) = b.sent main q := by
  unfold submit TerminalEntry.submit
  erw [dite_eq_left (b.passes main q)]
  rfl

theorem run : b.port.log ((b.principal main).run q) =
    b.port.log (b.fill main q) ++ b.port.log (b.sent main q) ∧
    b.port.output ((b.principal main).run q) = b.port.output (b.sent main q) :=
  paid_bind b.port (TerminalEntry.overhead (b.Z main) b.n) (b.fill main q)
    (b.submit main) (b.sent main q) (b.submit_eq main q)

end SurveyJob

end GI.LogSquared.Wide.Wire.RelativeEntry
end
