module

public import Isomorphism.LogSquared.PerfectRAM.Fields
public import Isomorphism.LogSquared.PrincipalRAM.Bridge

@[expose] public section

/-! # Recovering the seed and its stage from the same reached leaf -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


variable {ι : Type} {d : ι → ℕ} {C : ι → LivePlay.Contracts} {rest : ι → Bits}

def source (p : LivePlay.Site d C) (ha : ¬ p.only) (w : p.q.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal p.q.frame.action p.q.job.f) : Source :=
  ⟨ShortPrincipal.source p ha,w,hn⟩

theorem fields {p : α → LivePlay.Site d C} (h : RawPlay.Read Γ p rest)
    (ha : ∀ i, ¬ (p i).only) (w : ∀ i, (p i).q.job.Seed)
    (hn : ∀ i, ¬ GI.Vector.Affine.Principal (p i).q.frame.action (p i).q.job.f)
    (data : LivePlay.SeedData Γ p w) : Fields Γ (fun i => source (p i) (ha i) (w i) (hn i)) :=
  ⟨ShortPrincipal.fields h ha,data⟩

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
end
