module

public import Isomorphism.LogSquared.ProjectedRAM.Seed
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Dispatch
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Inputs

@[expose] public section

/-! # Reading either a final answer or a marked section from the search -/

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

variable (main : GI.CFSG) (hn : ∀ i, (z i).x.origin = none)

theorem first :
    Word Γ (fun i => Affine.Nonprincipal.dispatch (z i).T.action ((z i).first (hn i)).out) :=
  Affine.Nonprincipal.first h.data (fun i => (z i).view)
    (fun i => (z i).simple) (fun i => (z i).x.origin_none (hn i))

theorem hit (b : ∀ i, (z i).x.Reply) (hb : ∀ i, ((z i).first (hn i)).out = .inl (b i)) :
    Plays Γ (fun i => (z i).port.log ((z i).solve main))
      (fun i => (z i).reply ((z i).port.output ((z i).solve main))) := by
  have a := Affine.Data.firstHit (fun i => ((z i).first (hn i)).out) (h.first hn) b hb
  apply (Plays.done a).congr
  · intro i
    rw [(z i).search_log main (hn i),hb i,(z i).hit]
    rfl
  intro i
  rw [(z i).search_out main (hn i),hb i,(z i).hit]
  rfl

theorem seed (w : ∀ i, (z i).x.Seed) (hw : ∀ i, ((z i).first (hn i)).out = .inr (w i)) :
    Plays Γ (fun i => (z i).port.log ((z i).solve main))
      (fun i => (z i).reply ((z i).port.output ((z i).solve main))) := by
  have a := h.data.firstSeed (fun i => ((z i).first (hn i)).out) (h.first hn)
    (fun i => (z i).view) w hw
  have d : Marked.Data Γ (fun i => (z i).source (w i)) := ⟨⟨a⟩,h.degree,h.scale⟩
  apply (h.perfect main w d (fun i => (z i).room main (hn i) (w i))).congr
  · intro i
    rw [(z i).search_log main (hn i),hw i,(z i).seed]
    rfl
  intro i
  rw [(z i).search_out main (hn i),hw i,(z i).seed]

end Visible

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
