module

public import Isomorphism.LogSquared.PrincipalRAM.Origin

@[expose] public section

/-! # Restoring the ordered affine data from the current leaf and stage -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


variable {ι : Type} {d : ι → ℕ} {C : ι → LivePlay.Contracts} {rest : ι → Bits}

def source (p : LivePlay.Site d C) (ha : ¬ p.only) : Source :=
  ⟨p.v.x,p.job,p.points,ha⟩

theorem fields {p : α → LivePlay.Site d C} (h : RawPlay.Read Γ p rest)
    (ha : ∀ i, ¬ (p i).only) : Fields Γ (fun i => source (p i) (ha i)) := by
  have v := h.data.header
  refine ⟨v.given.measure,v.given.frame,v.lower,v.upper,v.pair,?_,h.data.leaf,?_,h.data.images⟩
  · exact Affine.Data.read v.job
  · apply Word.congr h.data.leaf.perms
    intro i
    simp only [source, Source.N, Source.M, Source.task, RawPlay.Call.job, RawPlay.item]
    erw [Layers.Affine.Route.compatible (p i).v (p i).q (p i).points]
    rfl

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
end
