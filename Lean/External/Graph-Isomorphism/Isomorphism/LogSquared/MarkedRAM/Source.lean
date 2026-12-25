module

public import Isomorphism.LogSquared.PerfectRAM.Checked
public import GIReduce.Bound.LogSquared.Active.Layout

@[expose] public section

/-! # The marked chart and the actual result of the orbit comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide

set_option maxHeartbeats 950000 in
structure Source where
  origin : ShortPerfect.Source
  main : GI.CFSG
  pair : origin.Grid × GI.Tables.Answer origin.top.range

namespace Source

variable (u : Source)
abbrev s := u.origin.s
abbrev N := u.origin.N
abbrev task := u.origin.task
abbrev w := u.origin.w
abbrev Orbit := u.origin.Orbit
abbrev L := u.origin.L
abbrev ambient := u.origin.ambient
abbrev top := u.origin.top
abbrev projected := u.origin.projected
abbrev quotientRows := u.origin.quotientRows
abbrev embed := u.origin.embed
abbrev base := Active.base u.s.q u.w
abbrev mark := u.origin.choice u.main u.base
abbrev Sync := u.quotientRows.group
abbrev Cover := Active.Cover u.s.q u.w u.mark
abbrev fullChart := Active.shortMap u.s.q u.w u.mark
abbrev π := u.task.orbitProjection u.s.x.F
abbrev dim := Active.degree u.s.q u.w u.mark
abbrev blockWidth := u.origin.localDegree u.main u.base
abbrev rowBlocks := GI.LogSquared.Affine.Marker.blocks u.s.gamma u.base u.mark u.π
abbrev transfer (i : u.Orbit) (g : u.N.G) := u.w.orbitRoute u.s.gamma u.base i g
abbrev topAction := u.quotientRows.action.toPerm

end Source

variable {α : Type}
structure Fields (Γ : Formula.Context α) (u : α → Source) : Prop where
  seen : ShortPerfect.Fields Γ (fun i => (u i).origin)

structure Scale (Γ : Formula.Context α) (u : α → Source) : Prop where
  main : GI.CFSG
  power : Num Γ (fun i => (Scales.mk (u i).s.x.d).P)
  degree : Num Γ (fun i => (u i).s.x.d)

variable {Γ : Formula.Context α} {u : α → Source}

theorem Fields.pull (h : Fields Γ u) {β : Type} {Δ : Formula.Context β} (e : β → α)
    (r : Γ.Key → Δ.Key) (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Fields Δ (fun z => u (e z)) :=
  ⟨h.seen.pull e r he⟩

theorem Scale.pull (h : Scale Γ u) {β : Type} {Δ : Formula.Context β} (e : β → α)
    (r : Γ.Key → Δ.Key) (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Scale Δ (fun z => u (e z)) :=
  ⟨h.main,h.power.pull e r he,h.degree.pull e r he⟩

theorem Scale.liftFin (h : Scale Γ u) (n : α → ℕ) :
    Scale (Γ.bindFin n) (fun i => u i.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart
end
