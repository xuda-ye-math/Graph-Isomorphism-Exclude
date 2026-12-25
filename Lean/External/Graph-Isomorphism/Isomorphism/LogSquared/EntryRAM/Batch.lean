module

public import Isomorphism.LogSquared.EntryRAM.Branch

@[expose] public section

/-! # The ordered list of displacement comparisons -/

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

namespace Trial
variable (z : Trial e r)

variable (main : GI.CFSG) (w : z.x.Seed)

abbrev Index := ((z.source w).orbit main).Index
abbrev rows := (z.source w).rows main
abbrev test (a b : z.Index main w) := Equations.test (z.rows main w) z.B (a,b)
abbrev batch := Equations.batch (z.rows main w) z.B
abbrev grid := Equations.grid (z.port.output (z.batch main w))

theorem log_batch :
    z.port.log (z.batch main w) =
      (Equations.pairs ((z.source w).orbit main).points.length).flatMap
        (fun y => z.port.log (z.test main w y.1 y.2)) := by
  unfold Sweep.Port.log events batch Equations.batch
  erw [GI.Tables.Collect.requests,List.flatMap_assoc]

theorem value (a b : z.Index main w) :
    z.grid main w a b = (z.port.output (z.test main w a b)).data := by
  have hp : (a,b) ∈ Equations.pairs ((z.source w).orbit main).points.length :=
    List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  unfold grid Equations.grid Sweep.Port.output batch Equations.batch
  erw [GI.Tables.Collect.at_index _ _ _ _ hp]

theorem accurate :
    Equations.Accurate (z.rows main w) (z.grid main w) :=
  Equations.accurate _ _ _ (z.scene.a.checks _)

theorem accepted :
    Equations.accepted (z.rows main w) z.T (z.grid main w) = true :=
  Equations.accepts _ _ _ (z.accurate main w)

abbrev table := Equations.table (z.rows main w) z.T (z.grid main w) (z.accepted main w)

end Trial

end GI.LogSquared.Wide.Wire.RelativeEntry
end
