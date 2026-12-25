module

public import Isomorphism.LogSquared.ProjectedRAM.Rows

@[expose] public section

/-! # Composing the entire displacement batch with the installed table -/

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

theorem perfect (room : ∀ i, Equations.Room (z i).s
    (((z i).source (w i)).orbit main).points.length
    (Equations.rowsBound (z i).port.j (z i).e) (z i).T.gens.length) :
    Plays Γ (fun i => (z i).port.log ((z i).perfect main (w i) (room i)))
      (fun i => (z i).reply ((z i).port.output ((z i).perfect main (w i) (room i)))) := by
  let last := fun i => (z i).last main (w i) (room i) (h.valid i)
  have next := (h.packet main w hw).bind (r := fun i => (z i).port.log (last i))
    (v := fun i => (z i).reply ((z i).port.output (last i))) (by
      intro β f packet
      have t := h.pull (Δ := Γ.reindex f) f ⟨id,fun _ _ => rfl⟩
      exact Marked.Data.head (p := fun i => (z (f i)).port) t.tables
        (fun i => (z (f i)).T) (fun i => (z (f i)).split) t.layout
        (fun i => (z (f i)).table main (w (f i)) (h.valid (f i)))
        (fun i => last (f i))
        (fun i => h.seen (f i) _ (Equations.table_size _ _ _ _ (room (f i)))) packet)
  exact next.congr (fun i => ((z i).perfect_log main (w i) (room i) (h.valid i)).symm)
    (fun i => congrArg (z i).reply
      ((z i).perfect_out main (w i) (room i) (h.valid i)).symm)

end Visible

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
