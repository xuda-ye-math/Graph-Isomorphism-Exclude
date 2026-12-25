module

public import Isomorphism.First.Quartic.Ordinary.RowClass.Detect
public import Isomorphism.First.Quartic.Ordinary.RowTrial.Seed
public import GIMachine.Quartic.Aligned.Common.Names

@[expose] public section

/-!
# Numbering the selected row classes in a side trial

The first index of each class is its name. The action transports
names and fixes unused indices. Both operations are derived from the
same comparison predicate used to construct the scheduled classes.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment

private theorem groupedData {α : Type} {Γ : Formula.Context α}
    {p : α → Rows.Panel} [∀ i, Finite (p i).G]
    {φ : α → ℝ} {S : ∀ i, Schedule (p i).x.P (φ i)}
    (D : ∀ i, Presented.Classes (x := (p i).x) (S i)) (v : Rows.Panel.Known Γ p)
    (label : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ a : ∀ j, Fin (p (e j)).k, Num Δ (fun j => (a j).val) →
        Num Δ (fun j => ((D (e j)).labels.name (a j)).val))
    (move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ j, (p (e j)).Q, Scan.Table Δ (fun j => (p (e j)).v (g j)) →
        ∀ a : ∀ j, Fin (p (e j)).k, Num Δ (fun j => (a j).val) →
          Num Δ (fun j => ((D (e j)).joined.P.rows (g j) (a j)).val)) :
    Rows.Panel.Known Γ (fun i => {p i with x := (D i).joined}) := by
  refine ⟨v.parameter,v.degree,v.topDegree,v.rows,v.marks,v.cover,v.top,v.numbered,
    v.action,?_,?_⟩
  · intro β Δ e inc y hy
    exact label inc _ (v.ownerAt inc y hy)
  intro β Δ e inc g hg
  let n := fun j => (p (e j)).k
  exact Scan.table (v.rows.weaken inc)
    (move (e := fun z => e z.1) (Δ := Δ.bindFin n)
      ⟨some ∘ inc.port,fun j b => inc.value j b.1⟩
      (fun z => g z.1) (hg.liftFin n) Sigma.snd (Num.finIndex Δ n))

structure Half (r : Tables.Rates) where
  x : Case r
  A : (x.R.presented true).Side
  aligned : x.R.Aligned true A

namespace Half

variable {r : Tables.Rates} (b : Half r)

abbrev side : Rows.LateSide := ⟨b.x.row,b.A⟩
abbrev D := b.x.R.classes b.x.main b.x.estimates (b.x.s.contains b.x.w) b.A b.aligned
abbrev p : Rows.Panel := {b.side.p with x := b.D.joined}

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {b : α → Half r}
    (h : Rows.LateSide.Given Γ (fun i => (b i).side))
include h

theorem label (a : ∀ i, (b i).side.Row) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((b i).D.labels.name (a i)).val) := by
  let n := fun i => (b i).p.k
  have test := (h.liftFin n).same (fun z => a z.1) Sigma.snd
    (ha.liftFin n) (Num.finIndex Γ n)
  exact firstFin h.panel.rows
    (p := fun i j => (b i).D.labels.same (a i) j = true)
    test (fun i => (b i).D.labels.name (a i)) (fun _ => Names.related _ _)
    (fun _ _ => GI.RAM.Quartic.Aligned.Common.earlier _ _ _)

theorem move (g : ∀ i, (b i).p.Q)
    (hg : Scan.Table Γ (fun i => (b i).p.v (g i)))
    (a : ∀ i, (b i).side.Row) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((b i).p.x.P.rows (g i) (a i)).val) := by
  have val := label (b := b) h (fun i => (b i).side.p.x.P.rows (g i) (a i))
    ((h.panel.row g hg).apply (j := a) ha)
  apply ((label (b := b) h a ha).iteEq ha val ha).congr
  intro i
  change _ = (if (b i).D.labels.name (a i) = a i then
    (b i).D.labels.name ((b i).side.p.x.P.rows (g i) (a i)) else a i).val
  simp only [Fin.val_inj]
  split <;> rfl

theorem joined : Rows.Panel.Known Γ (fun i => (b i).p) :=
  groupedData (p := fun i => (b i).side.p)
    (fun i => (b i).D) h.panel
    (fun {_ _ e} inc => label (b := fun j => b (e j)) (h.weaken inc))
    (fun {_ _ e} inc => move (b := fun j => b (e j)) (h.weaken inc))

end Half
end GI.Quartic.OrdinaryRAM.Regular.RowTrial
