module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Extension

@[expose] public section

/-! # Following a direct factor and computing the intervening normalizer -/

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
open GI.RAM.First.Direct.Coordinate
open GI.Tables.Label.Columns
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

theorem track (j : ∀ i, (Work.seed (p i) (y i)).Index)
    (hj : Num Γ (fun i => (j i).val)) (g : ∀ i, (p i).x.H)
    (hg : Scan.Table Γ (fun i => (p i).x.D.base.action (g i))) :
    Num Γ (fun i => (index (Work.seed (p i) (y i)) (j i) (g i)).val) ∧
    Scan.Table Γ (fun i => (p i).x.D.base.action
      (normalizer (Work.seed (p i) (y i)) (j i) (g i))) := by
  let w := fun i => Work.seed (p i) (y i)
  have step : Scan.Table Γ (fun i => (p i).x.D.base.action ((w i).pos (j i) * g i)) :=
    Word.congr ((h.position j hj).mul hg h.size) (fun _ => by simp only [map_mul,w])
  let k := fun i => index (w i) (j i) (g i)
  have hk := GI.RAM.First.Affine.Chart.Orbit.sectionIndex
    (fun i => Work.part (p i) (y i)) w h.size h.seeded.marker h.seeded.root h.seeded.reps
    (fun i => (w i).pos (j i) * g i) step k (fun _ => located _ _ _)
  refine ⟨hk,?_⟩
  apply Word.congr (step.mul ((h.position k hk).inv h.size) h.size)
  intro i
  simp only [normalizer,map_mul,map_inv,k,w]

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
