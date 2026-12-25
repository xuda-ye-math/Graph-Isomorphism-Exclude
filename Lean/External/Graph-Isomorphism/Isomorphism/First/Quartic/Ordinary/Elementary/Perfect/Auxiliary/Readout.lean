module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Allowed
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Rebase
public import GIMachine.First.Lift.Action

@[expose] public section

/-!
# Reading the outer coordinate from the chart

The first block of the numbered permutation displays its top.
The paired lift defining `orbitRead` has exactly this value because
each chart element is represented by a synchronised tuple.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Types

namespace Source

variable (u : Source)

abbrev tailWidth := u.L.count + u.L.count * u.blockWidth
abbrev readout := u.Top.subtype
abbrev theta : u.Cover →* u.Top := u.task.orbitRead u.s.x.F u.w
abbrev exposedTop : u.Cover →* Perm u.s.x.F.degree := u.readout.comp u.theta
abbrev enter : u.N.G →* u.Cover := u.fullChart.rangeRestrict.comp u.quotientRows.together
abbrev oldSide : List u.Cover := u.N.gens.map u.enter
abbrev ChartCoset := GeneratorCoset u.Cover
abbrev ChartAnswer := GI.Tables.Answer u.Cover
abbrev Request := GI.Abelian.Preliminary.Request u.Cover
abbrev question (v : u.ChartCoset) : u.Request := ⟨u.oldSide,v⟩
abbrev shifts (v : u.ChartCoset) := Lifts.compute u.Cover.subtype u.readout
  u.Cover.subtype_injective u.Top.subtype_injective u.theta (u.question v).first
abbrev normalized (v : u.ChartCoset) : u.Request := (u.question v).rebase u.theta (u.shifts v)
def requestWord (r : u.Request) := (Jobs.requestCodec u.dim).put
  (r.first.map u.Cover.subtype,r.second.project u.Cover.subtype)

theorem chart_left (z : u.Sync) (j : Fin u.s.x.F.degree) :
    u.fullChart z (Fin.castAdd u.tailWidth j) =
    Fin.castAdd u.tailWidth ((u.quotientRows.outer z).val j) :=
  GI.RAM.First.Lift.left ((u.quotientRows.outer z).val,
    Wreath.numbered u.L.count (MonoidHom.id (Perm u.blockWidth)) (u.rowBlocks z)) j

theorem chart_read (z : u.Sync) :
    u.theta (u.fullChart.rangeRestrict z) = u.quotientRows.outer z :=
  ChartAnswer.readTop_apply u.quotientRows.outer u.fullChart
    (u.w.orbitChart_top u.s.gamma u.base u.π u.readout u.Top.subtype_injective)
    u.synchronized (u.w.orbitGenerators_eq u.s.gamma u.π) u.readout u.Top.subtype_injective z

theorem exposes (y : u.Cover) (j : Fin u.s.x.F.degree) :
    y.val (Fin.castAdd u.tailWidth j) =
    Fin.castAdd u.tailWidth (u.exposedTop y j) := by
  obtain ⟨z,rfl⟩ := u.fullChart.rangeRestrict_surjective y
  exact (u.chart_left z j).trans
    (congrArg (fun y : u.Top => Fin.castAdd u.tailWidth (y.val j)) (u.chart_read z).symm)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem chartTop (y : ∀ i, (u i).Cover)
    (hy : Scan.Table Γ (fun i => (y i).val)) :
    Scan.Table Γ (fun i => (u i).exposedTop (y i)) :=
  Atom.Pointwise.left_table (m := fun i => (u i).tailWidth)
    h.basic.degree hy (fun i => (u i).exposes (y i))

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

theorem tailWidth : Num Γ (fun i => (u i).tailWidth) :=
  h.count.add (h.count.mul (h.blockWidth hw))

theorem chartTops (ys : ∀ i, List (u i).Cover)
    (hy : PermList Γ (fun i => (ys i).map (u i).Cover.subtype)) :
    PermList Γ (fun i => (ys i).map (u i).exposedTop) :=
  Atom.Pointwise.left_list ys (fun i => ⇑(u i).exposedTop) (fun i => ⇑(u i).Cover.subtype)
    h.basic.degree (h.tailWidth hw) hy (fun i => (u i).exposes)

theorem oldSide :
    PermList Γ (fun i => (u i).oldSide.map (u i).Cover.subtype) := by
  apply Word.congr (h.together_list hw (fun i => (u i).N.gens) h.seed.perms)
  intro i
  dsimp only [Source.oldSide]
  erw [List.map_map,List.map_map]
  rfl

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
