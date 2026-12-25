module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Merge

@[expose] public section

/-! # Selecting the simple component without assuming one parent orbit -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
namespace Work
variable (z : Problem) (t : Request z)

abbrev part := Joint.Section.ofJob z.x.D t

end Work

open GI.RAM.First.Affine.Chart
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem seeded : Direct.Seeded Γ (fun i => Work.part (p i) (y i))
    (fun i => Work.seed (p i) (y i)) := by
  let u := fun i => Work.part (p i) (y i)
  obtain ⟨marker,root⟩ := Seed.sectionSeed u h.size h.low h.high
  exact ⟨marker,root,Orbit.sectionReps u _ h.size marker root h.seen.scope.gens⟩

theorem orderTest {c : α → ℕ} (hc : Num Γ c) :
    Num Γ (fun i => bit ((Work.seed (p i) (y i)).order ≤ c i)) := by
  let u := fun i => Work.part (p i) (y i)
  exact Seed.sectionTest u (fun i => (u i).seed) h.size
    (Seed.relations u h.low) h.seeded.root hc

theorem order {c : α → ℕ} (hc : Num Γ c)
    (small : ∀ i, (Work.seed (p i) (y i)).order ≤ c i) :
    Num Γ (fun i => (Work.seed (p i) (y i)).order) := by
  let u := fun i => Work.part (p i) (y i)
  exact Seed.sectionOrder u (fun i => (u i).seed) h.size
    (Seed.relations u h.low) h.seeded.root hc small

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
