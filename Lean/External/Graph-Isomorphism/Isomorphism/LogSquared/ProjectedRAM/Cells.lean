module

public import Isomorphism.LogSquared.ProjectedRAM.Batch

@[expose] public section

/-! # Comparing the two displacement vectors at each requested pair -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ProjectedPlay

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


namespace Visible
variable {z : α → Route} (h : Visible Γ z)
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
  apply (g.compare (fun i => ((z (e i)).rows main (w (e i))).source (a i))
    (fun i => ((z (e i)).rows main (w (e i))).target (b i))
    (k.vectors main g.data a ha).1 (k.vectors main g.data b hb).2).congr
  · exact fun _ => rfl
  exact fun i => congrArg (z (e i)).reply
    ((z (e i)).value main (w (e i)) (a i) (b i)).symm

theorem packet :
    Plays Γ (fun i => (z i).port.log ((z i).batch main (w i)))
      (fun i => (((z i).table main (w i) (h.valid i)).packet (z i).T).encode) := by
  apply (hw.square main (fun i => (z i).T) (fun _ => rfl) (fun i => (z i).gens)
    (fun i => (z i).grid main (w i))
    (fun i a b => (z i).port.log ((z i).test main (w i) a b))
    (h.cells main w hw) (fun i => (z i).accepted main (w i) (h.valid i))).congr
  · exact fun i => ((z i).log_batch main (w i)).symm
  exact fun _ => rfl

end Visible

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
