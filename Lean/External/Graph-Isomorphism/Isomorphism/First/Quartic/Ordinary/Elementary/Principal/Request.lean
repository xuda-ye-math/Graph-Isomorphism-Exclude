module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Readout

@[expose] public section

/-!
# The precise request of a successful synchronization
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h

variable (t : ∀ i, (u i).TopAnswer)
    (ht : Word Γ (fun i => Jobs.response (u i).readout (t i)))
    (v : ∀ i, (u i).ChartCoset)
    (hv : ∀ i, (u i).allowed (w i) (t i) = some (v i))

include ht hv

theorem allowedCoset :
    Word Γ (fun i => ShortRead.Pullback.coset (u i).Cover.subtype (v i)) := by
  have h₁ := h.allowed t ht
  have hc := ShortRead.Pullback.content (fun i => (u i).Cover.subtype)
    (fun i => (u i).allowed (w i) (t i)) h.fields.width h₁
  apply hc.congr
  intro i
  rw [hv]
  rfl

theorem request (b : ∀ i, (u i).Probe)
    (hb : Word Γ (fun i => Jobs.response (u i).overKernel (b i))) :
    Word Γ (fun i => (u i).chartWord (b i) ((u i).normalized (v i))) :=
  h.fields.chartWord b hb _ (h.fields.normalized v (h.allowedCoset t ht v hv))

theorem restored (c : ∀ i, (u i).ChartAnswer)
    (hc : Word Γ (fun i => Jobs.response (u i).Cover.subtype (c i))) :
    Word Γ (fun i => Jobs.response (u i).Cover.subtype
      (((u i).question (v i)).restore (u i).theta ((u i).shifts (v i)) (c i))) :=
  h.fields.restored v (h.allowedCoset t ht v hv) c hc

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
