module

public import Isomorphism.LogSquared.RelativeRAM.Power.Limit

@[expose] public section

/-! # Filter a listing by subgroup membership without changing any representative -/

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

namespace Tag
variable (t : Tag)
abbrev group := t.child.action.toPerm.range
abbrev project : t.group →* Perm t.k := t.group.subtype
abbrev part := t.S.part.group
def keep (g : t.group) := @decide (g ∈ t.part) (t.S.part.test g)
abbrev selected := t.img.elements.filter t.keep

theorem part_eq : t.partRows = t.selected.map t.project := by
  unfold partRows localGroup Star.partList
  rw [List.attachWith_map_val (f := fun x : t.group => x.val)]
  rfl

theorem kept (g : t.group) : t.keep g = true ↔ g ∈ t.part := by
  let := t.S.part.test
  exact decide_eq_true_iff

end Tag

variable {t : α → Tag}
structure Screen (Γ : Formula.Context α) (t : α → Tag) : Prop where
  size : Num Γ (fun i => (t i).k)
  images : PermList Γ (fun i => (t i).imageRows)
  test : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (t (e i)).group, Scan.Table Δ (fun i => (t (e i)).project (g i)) →
      Num Δ (fun i => bit (g i ∈ (t (e i)).part))

theorem Screen.sublist (h : Screen Γ t) : PermList Γ (fun i => (t i).partRows) := by
  let l := fun i => (t i).img.elements
  let k := fun i => (l i).length
  let f := fun i => (t i).project
  have len : Num Γ k := h.images.count.congr fun _ => List.length_map _
  have g := Atom.Probe.entries (l := l) (f := fun i => ⇑(f i)) h.images h.size
  have a := h.test (Δ := Γ.bindFin k) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun i => (l i.1).get i.2) g
  have p := Atom.Probe.singleIf (p := fun i : Σ i, Fin (k i) =>
    (t i.1).keep ((l i.1).get i.2) = true) g
    (a.congr fun i => congrArg bit (propext ((t i.1).kept _).symm))
  apply Word.congr (Atom.Probe.collect (l := l) (fun i x =>
    if (t i).keep x then [f i x] else []) len p)
  intro i
  exact congrArg (Codec.permutation _).list.put
    ((Atom.Probe.filter_eq (f i) (l i) (t i).keep).symm.trans (t i).part_eq.symm)

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
