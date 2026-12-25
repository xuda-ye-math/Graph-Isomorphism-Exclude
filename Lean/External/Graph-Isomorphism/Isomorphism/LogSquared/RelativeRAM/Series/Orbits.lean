module

public import Isomorphism.LogSquared.RelativeRAM.Series.Test

@[expose] public section

/-! # Parent orbits for a possibly nonfaithful row action -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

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

open GI.Quartic.OrdinaryRAM.Regular.Rows

def view (x : Fiber) : Atom.View where
  G := x.H
  X := Fin x.s
  eqG := x.D.base.injective.decidableEq
  D := x.D.base.domain
  n := x.s
  e := Equiv.refl _
  order := List.map_id _

theorem act (x : Fiber) : (view x).act = x.D.base.action := by
  apply MonoidHom.ext
  intro g
  change (Equiv.refl _).permCongrHom ((RightAction.ofPerm x.D.base.action).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

structure Row (x : Fiber) where
  B : Subgroup x.H
  U : Subgroup x.H
  [normalB : B.Normal]
  [normalU : U.Normal]
  K : Tables.Fixed.Factor x.s B U
  n : ℕ
  ρ : RightAction x.H (Fin n)

attribute [instance] Row.normalB Row.normalU

abbrev Row.p {x : Fiber} (w : Row x) := w.K.orbits w.ρ

abbrev Section.row {x : Fiber} (w : Section x) : Row x :=
  ⟨w.B,w.U,w.K,w.n,w.ρ⟩

structure Seen {x : α → Fiber} (Γ : Formula.Context α) (v : ∀ i, Row (x i)) : Prop where
  scope : Arena Γ x
  rows : Num Γ (fun i => (v i).n)
  high : PermList Γ (fun i => (v i).K.upper.map (x i).D.base.action)
  columns : Scan.Batch Γ (fun i => (x i).D.base.gens.map
    ((x i).D.base.action.prod (v i).ρ.toPerm))

theorem Read.seen {x : α → Fiber} {v : ∀ i, Section (x i)} (h : Read Γ v) :
    Seen Γ (fun i => (v i).row) :=
  ⟨h.scope,h.rows,h.high,h.columns⟩

def Row.system {x : Fiber} (v : Row x) : Orbits.System where
  v := view x
  n := v.n
  ρ := v.ρ
  U := v.U
  normal := v.normalU
  gens := v.K.upper
  generates := v.K.high

variable {x : α → Fiber} {v : ∀ i, Row (x i)}

namespace Seen
variable (h : Seen Γ v)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Seen Δ (fun i => v (e i)) :=
  ⟨h.scope.pull inc,h.rows.weaken inc,Word.weaken h.high inc,Word.weaken h.columns inc⟩

theorem paired (l : ∀ i, List (x i).H)
    (hl : PermList Γ (fun i => (l i).map (x i).D.base.action)) :
    Scan.Batch Γ (fun i => (l i).map ((x i).D.base.action.prod (v i).ρ.toPerm)) :=
  TablesRun.action_on (fun i => (x i).D.base) (fun i => (v i).ρ) l h.scope.degree h.rows h.columns hl

theorem image (g : ∀ i, (x i).H) (hg : Scan.Table Γ (fun i => (x i).D.base.action (g i))) :
    Scan.Table Γ (fun i => (v i).ρ.toPerm (g i)) := by
  have pair := h.paired (fun i => [g i])
    ((Num.const Γ 1).put.append (Word.append hg (Word.const Γ [])))
  have right := First.Direct.Extension.right h.scope.degree h.rows pair
  exact right.get h.rows (i := fun _ => ⟨0,Nat.lt_succ_self 0⟩) (Num.const Γ 0)

theorem orbits : Orbits.Known Γ (fun i => (v i).system) := by
  refine ⟨h.scope.degree,h.rows,?_,?_⟩
  · apply Word.congr h.high
    intro i
    simp only [Row.system,act]
    rfl
  intro β Δ e inc g hg
  apply (h.pull inc).image g
  apply Word.congr hg
  intro i
  simp only [Row.system,act]
  rfl

theorem parents : Num Γ (fun i => (v i).p.count) := h.orbits.classes

end Seen

end GI.LogSquared.Wide.Wire.RelativeCascade
end
