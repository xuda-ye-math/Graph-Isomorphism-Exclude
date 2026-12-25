module

public import Isomorphism.LogSquared.RelativeRAM.Power.Roster

@[expose] public section

/-! # Read the child roster of a tagged source directly from the layer -/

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

structure Tag extends Level where
  a : Fin m
  E : ℕ
  W : ℕ
  S : Star.Site (p.children a).action (Wide.width x.X.d x.X.w) E W

namespace Tag
variable (t : Tag)
abbrev child := t.p.children t.a
abbrev D := Scope.stabilizer t.x.D.base t.σ t.a
abbrev inside := Star.inside t.p t.a t.fixed
abbrev y := nested t.x t.σ t.a t.inside
abbrev k := t.child.points.length
abbrev roster := First.Align.sourceRows t.p t.a
abbrev cut (g : t.x.H) : Cut := ⟨t.x,t.n,t.m,t.ρ,t.σ,t.a,t.c,g,t.inside⟩
abbrev window (g : t.x.H) : Window := ⟨t.cut g,t.k,t.child.atRow⟩
end Tag

structure TagData (Γ : Formula.Context α) (t : α → Tag) : Prop where
  data : Fields Γ (fun i => (t i).toLevel)
  point : Num Γ (fun i => (t i).a.val)

namespace TagData
variable {t : α → Tag} (h : TagData Γ t)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    TagData Δ (fun i => t (e i)) := ⟨h.data.pull inc,h.point.weaken inc⟩

theorem roster : Word Γ (fun i => Codec.nat.list.put (t i).roster) :=
  h.data.roster (fun i => (t i).a) h.point

theorem count : Num Γ (fun i => (t i).k) :=
  h.data.len (fun i => (t i).a) h.point

theorem window (g : ∀ i, (t i).x.H)
    (hg : Scan.Table Γ (fun i => (t i).x.D.base.action (g i))) :
    WindowData Γ (fun i => (t i).window (g i)) := by
  have c := TablesRun.strip_header (p := fun i => columns (t i).x.D.base (t i).σ)
    h.data.coord.size h.data.count h.data.top
  refine ⟨⟨h.data.phys,h.data.coord,h.data.table,h.data.count,c,h.point,hg⟩,h.count,?_⟩
  intro β Δ e inc j hj
  exact (Restrict.atIndex_num (h.roster.weaken inc) hj).congr
    (fun i => First.Align.source_at (t (e i)).p (t (e i)).a (j i))

end TagData

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
