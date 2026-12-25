module

public import Isomorphism.LogSquared.RelativeRAM.Power.Sublist

@[expose] public section

/-! # Compute membership from generators in the child permutation domain -/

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

variable {t : α → Tag}

theorem screen_of_gens (s : Num Γ (fun i => (t i).k))
    (w : PermList Γ (fun i => (t i).imageRows)) (l : ∀ i, List (Perm (t i).k))
    (hl : PermList Γ l)
    (e : ∀ i, listGroup (l i) = (t i).part.map (t i).project) :
    Screen Γ t := by
  refine ⟨s,w,?_⟩
  intro β Δ f inc g hg
  have r : PermList Δ (fun i => l (f i)) := Word.weaken hl inc
  apply (r.member hg (s.weaken inc)).congr
  intro i
  rw [e,Subgroup.mem_map_iff_mem (t (f i)).group.subtype_injective]

theorem screen_of_whole (s : Num Γ (fun i => (t i).k))
    (w : PermList Γ (fun i => (t i).imageRows))
    (e : ∀ i, (t i).part = ⊤) : Screen Γ t := by
  refine ⟨s,w,?_⟩
  intro β Δ f _ g _
  apply (Num.const Δ 1).congr
  intro i
  exact (bit_true (show g i ∈ (t (f i)).part by rw [e]; trivial)).symm

theorem Screen.cutoff (h : Screen Γ t) : Num Γ (fun i => (t i).localGroup.elements.length) :=
  h.sublist.count.congr (fun _ => List.length_map _)

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
