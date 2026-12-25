module

public import Isomorphism.LogSquared.RecoveryRAM.Known

@[expose] public section

/-! # Restoring ambient cosets before assembling the grid -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced


namespace Known
variable {b : α → Board} (h : Known Γ b)
include h

variable (q : ∀ i, (b i).N.VectorPair)
    (hs : Word Γ (fun i => (b i).parent.row (q i).source))
    (ht : Word Γ (fun i => (b i).parent.row (q i).target))
include hs ht

theorem entry (a c : ∀ i, (b i).C.Row)
    (ha : Num Γ (fun i => (a i).val)) (hc : Num Γ (fun i => (c i).val)) :
    Plays Γ (fun i => (b i).port.log ((b i).cell (q i) (a i) (c i)))
      (fun i => (b i).entry (q i) (a i) (c i)) := by
  have l := row h.data (fun i => (b i).view) h.last a ha (fun i => (q i).source) hs
  have r := row h.data (fun i => (b i).view) h.last c hc (fun i => (q i).target) ht
  have cell := h.child.compare (fun i => (b i).C.row (q i).source (a i))
    (fun i => (b i).C.row (q i).target (c i)) l r
  apply cell.finish
  intro β e hw
  have k := h.reindex e
  exact lifted k.data (fun i => (b (e i)).view) k.last
    (fun i => a (e i)) (fun i => c (e i)) (ha.reindex e) (hc.reindex e)
    (fun i => (b (e i)).grid (q (e i)) (a (e i),c (e i)))
    (hw.congr fun i => congrArg (fun y => (b (e i)).child.reply y.data)
      ((b (e i)).value (q (e i)) (a (e i)) (c (e i))).symm)

theorem grid :
    Plays Γ (fun i => (b i).port.log ((b i).fill (q i)))
      (fun i => Batch.packed (fun a => Batch.packed ((b i).entry (q i) a))) := by
  have cells : Batch.Pairs Γ (n := fun i => (b i).C.reps.length)
      (fun i a c => (b i).port.log ((b i).cell (q i) a c))
      (fun i => (b i).entry (q i)) := by
    intro β Δ e r he a c ha hc
    exact (h.pull (Δ := Δ) e ⟨r,he⟩).entry (fun i => q (e i))
      (hs.pull e r he) (ht.pull e r he) a c ha hc
  exact (Plays.square h.length cells).congr (fun i => (b i).log (q i)) (fun _ => rfl)

end Known

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
