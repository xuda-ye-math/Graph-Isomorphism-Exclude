module

public import Isomorphism.LogSquared.ProjectedRAM.Dispatch

@[expose] public section

/-! # Replay of the projected solver in either layout given the vector procedure -/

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

theorem reindex {β : Type} (e : β → α) :
    Visible (Γ.reindex e) (fun i => z (e i)) :=
  h.pull e ⟨id,fun _ _ => rfl⟩

variable (main : GI.CFSG)

theorem search (hn : ∀ i, (z i).x.origin = none) :
    Plays Γ (fun i => (z i).port.log ((z i).solve main))
      (fun i => (z i).reply ((z i).port.output ((z i).solve main))) := by
  let t := fun i => ((z i).first (hn i)).out
  apply Plays.cases (Affine.Data.seedFlag t (h.first hn))
  · let e := @Subtype.val α (fun i => (t i).isRight = true)
    have hex (i : {i // (t i).isRight = true}) : ∃ w, t (e i) = .inr w := by
      have hi : (t (e i)).isRight = true := i.property
      cases eq : t (e i) <;> rw [eq] at hi
      · contradiction
      · exact ⟨_,rfl⟩
    choose w hw using hex
    exact (h.reindex e).seed main (fun i => hn (e i)) w hw
  let e := @Subtype.val α (fun i => ¬(t i).isRight = true)
  have hex (i : {i // ¬(t i).isRight = true}) : ∃ b, t (e i) = .inl b := by
    have hi : ¬(t (e i)).isRight = true := i.property
    cases eq : t (e i) <;> rw [eq] at hi
    · exact ⟨_,rfl⟩
    · exact (hi rfl).elim
  choose b hb using hex
  exact (h.reindex e).hit main (fun i => hn (e i)) b hb

theorem solve :
    Plays Γ (fun i => (z i).port.log ((z i).solve main))
      (fun i => (z i).reply ((z i).port.output ((z i).solve main))) := by
  apply Plays.cases h.data.originFlag
  · let e := @Subtype.val α (fun i => (z i).x.origin.isSome = true)
    choose v hv using fun i => Option.isSome_iff_exists.mp
      (show (z (e i)).x.origin.isSome = true from i.property)
    have k := h.reindex e
    apply (k.compare v (fun i => (z (e i)).x.target + v i)
      (k.data.originRow v hv) (k.data.shiftedRow v hv)).congr
    · exact fun i => ((z (e i)).translation_log main (v i) (hv i)).symm
    exact fun i => congrArg (z (e i)).reply
      ((z (e i)).translation_out main (v i) (hv i)).symm
  let e := @Subtype.val α (fun i => ¬(z i).x.origin.isSome = true)
  exact (h.reindex e).search main (fun i => Option.not_isSome_iff_eq_none.mp i.property)

end Visible

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
