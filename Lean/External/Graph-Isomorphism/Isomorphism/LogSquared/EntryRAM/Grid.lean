module

public import Isomorphism.LogSquared.EntryRAM.Fill

@[expose] public section

/-! # Reading and lifting the vector-pair replies -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Induced
namespace Known
variable {b : α → SurveyJob e r} (h : Known Γ b) (main : GI.CFSG) (f : Renders)
include h

theorem length : Num Γ (fun i => ((b i).Y main).reps.length) :=
  count h.data (fun i => (b i).b.view) (h.record main)

include f
variable (q : ∀ i, (b i).M.VectorPair)
    (hs : Word Γ (fun i => ((b i).trial main).stage.row (q i).source))
    (ht : Word Γ (fun i => ((b i).trial main).stage.row (q i).target))
include hs ht

theorem entry (a c : ∀ i, ((b i).Y main).Row)
    (ha : Num Γ (fun i => (a i).val)) (hc : Num Γ (fun i => (c i).val)) :
    Plays Γ (fun i => (b i).port.log ((b i).cell main (q i) (a i) (c i)))
      (fun i => (b i).entry main (q i) (a i) (c i)) := by
  have l := row h.data (fun i => (b i).b.view) (h.record main) a ha (fun i => (q i).source) hs
  have r := row h.data (fun i => (b i).b.view) (h.record main) c hc (fun i => (q i).target) ht
  have cell := (h.pairs main f).compare (fun i => ((b i).Y main).row (q i).source (a i))
    (fun i => ((b i).Y main).row (q i).target (c i)) l r
  apply cell.finish
  intro β e hw
  have k := h.reindex e
  exact lifted k.data (fun i => (b (e i)).b.view) (k.record main)
    (fun i => a (e i)) (fun i => c (e i)) (ha.reindex e) (hc.reindex e)
    (fun i => (b (e i)).sheet main (q (e i)) (a (e i),c (e i)))
    (hw.congr fun i => congrArg (fun y => ((b (e i)).field main).reply y.data)
      ((b (e i)).value main (q (e i)) (a (e i)) (c (e i))).symm)

theorem grid :
    Plays Γ (fun i => (b i).port.log ((b i).fill main (q i)))
      (fun i => Batch.packed (fun a => Batch.packed ((b i).entry main (q i) a))) := by
  have cells : Batch.Pairs Γ (n := fun i => ((b i).Y main).reps.length)
      (fun i a c => (b i).port.log ((b i).cell main (q i) a c))
      (fun i => (b i).entry main (q i)) := by
    intro β Δ e r he a c ha hc
    exact (h.pull (Δ := Δ) (f := e) ⟨r,he⟩).entry main f (fun i => q (e i))
      (hs.pull e r he) (ht.pull e r he) a c ha hc
  exact (Plays.square (h.length main) cells).congr (fun i => (b i).log main (q i)) (fun _ => rfl)
end Known

end GI.LogSquared.Wide.Wire.RelativeEntry
end
