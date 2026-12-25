module

public import Isomorphism.LogSquared.EntryRAM.Return

@[expose] public section

/-! # Solving the simple affine stage through the principal comparison -/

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

namespace Known
variable {z : α → SurveyJob e r} (h : Known Γ z) (main : GI.CFSG) (f : Renders)
include h f

theorem principal (q : ∀ i, (z i).M.VectorPair)
    (hs : Word Γ (fun i => ((z i).trial main).stage.row (q i).source))
    (ht : Word Γ (fun i => ((z i).trial main).stage.row (q i).target)) :
    Plays Γ (fun i => (z i).port.log (((z i).principal main).run (q i)))
      (fun i => Solvable.reply (z i).act ((z i).port.output (((z i).principal main).run (q i)))) := by
  let out := fun i => (z i).sent main (q i)
  have k := (h.grid main f q hs ht).bind (r := fun i => (z i).port.log (out i))
    (v := fun i => Solvable.reply (z i).act ((z i).port.output (out i))) (by
      intro β g hw
      have a := h.reindex g
      exact a.supply.table (fun i => (z (g i)).p) (M := fun i => (z (g i)).M)
        (fun i => (z (g i)).b.i) (RelativeTuplePlay.cells main r)
        (fun i => (z (g i)).b.bounds) (fun i => (z (g i)).table main (q (g i)))
        (fun i => (z (g i)).visible main (q (g i))) (fun i => (z (g i)).fits main (q (g i)))
        (a.packet main (fun i => q (g i)) hw))
  exact k.congr (fun i => ((z i).run main (q i)).1.symm)
    (fun i => congrArg (Solvable.reply (z i).act) ((z i).run main (q i)).2.symm)

theorem active : Active Γ (fun i => (z i).trial main) := by
  refine ⟨h.supply,h.data,?_⟩
  intro β Δ g inc q hs ht
  exact (h.pull inc).principal main f q hs ht

theorem play :
    Plays Γ (fun i => (z i).port.log (((z i).trial main).solve main))
      (fun i => Solvable.reply (z i).act ((z i).port.output (((z i).trial main).solve main))) :=
  (h.active main f).solve main

end Known

end GI.LogSquared.Wide.Wire.RelativeEntry
end
