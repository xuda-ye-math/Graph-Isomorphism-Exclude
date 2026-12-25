module

public import Isomorphism.LogSquared.RelativeRAM.Power.Child

@[expose] public section

/-! # Keep metadata fixed while the physical child replies arrive -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

abbrev Tag.blank (t : Tag) := t.shell (fun _ _ => none)

structure Blueprint (Γ : Formula.Context α) (t : α → Shell) : Prop extends Layout Γ (fun i => (t i)) where
  count : Num Γ (fun i => (t i).m)
  top : Scan.Batch Γ (fun i => ((t i).cut 1).top)
  point : Num Γ (fun i => (t i).a.val)

variable {t : α → Shell}

theorem Blueprint.pull (p : Blueprint Γ t) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Blueprint Δ (fun i => t (e i)) :=
  ⟨⟨p.bound.weaken inc,p.degree.weaken inc,Word.weaken p.parent inc,
    p.leaf.weaken inc,p.levels.weaken inc⟩,p.count.weaken inc,Word.weaken p.top inc,
    p.point.weaken inc⟩

abbrev Profile (Γ : Formula.Context α) (u : α → Tag) := Blueprint Γ (fun i => (u i).blank)

theorem TagData.desc {t : α → Tag} (h : TagData Γ t) (p : Profile Γ t)
    (c : Scan.Batch Γ (fun i => columns (t i).D.base (t i).child.action))
    (z : ∀ i, Cells ((t i).σ.stabilizer (t i).a) (t i).k)
    (w : Word Γ (fun i => Focus.grid (t i).D.base (z i))) :
    Description Γ (fun i => (t i).shell (z i)) := by
  refine ⟨⟨p.bound,p.degree,p.parent,p.leaf,p.levels⟩,h.data.phys,
    ⟨h.data.coord.head⟩,?_,p.count,p.top,p.point⟩
  apply (h.data.coord.size.put.append (h.count.put.append (Word.append c w))).congr
  intro i
  change _ = (packet (t i).D.base (t i).child.action (z i)).encode
  rfl

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
