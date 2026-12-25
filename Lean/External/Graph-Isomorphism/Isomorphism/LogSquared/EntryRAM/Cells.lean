module

public import Isomorphism.LogSquared.EntryRAM.Batch
public import Isomorphism.LogSquared.DisplacementRAM.Square

@[expose] public section

/-! # Encoding the displacement table in the subframe numbering -/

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

namespace Active
variable {z : α → Trial e r} (h : Active Γ z)
include h

variable (main : GI.CFSG) (w : ∀ i, (z i).x.Seed)
    (hw : Marked.Data Γ (fun i => (z i).source (w i)))
include hw

theorem cells :
    Batch.Pairs Γ (fun i a b => (z i).port.log ((z i).test main (w i) a b))
      (fun i a b => (z i).reply ((z i).grid main (w i) a b)) := by
  intro β Δ e r he a b ha hb
  have g := h.pull (Δ := Δ) e ⟨r,he⟩
  have k := hw.pull (Δ := Δ) e r he
  apply (g.stage.compare (fun i => ((z (e i)).rows main (w (e i))).source (a i))
    (fun i => ((z (e i)).rows main (w (e i))).target (b i))
    (k.vectors main g.data a ha).1 (k.vectors main g.data b hb).2).congr
  · exact fun _ => rfl
  exact fun i => congrArg (z (e i)).reply
    ((z (e i)).value main (w (e i)) (a i) (b i)).symm

theorem packet :
    Plays Γ (fun i => (z i).port.log ((z i).batch main (w i)))
      (fun i => (((z i).table main (w i)).packet (z i).T).encode) := by
  apply (hw.square main (fun i => (z i).T) (fun i => (z i).action_eq) (fun _ => rfl)
    (fun i => (z i).grid main (w i))
    (fun i a b => (z i).port.log ((z i).test main (w i) a b))
    (h.cells main w hw) (fun i => (z i).accepted main (w i))).congr
  · exact fun i => ((z i).log_batch main (w i)).symm
  exact fun _ => rfl

end Active

end GI.LogSquared.Wide.Wire.RelativeEntry
end
