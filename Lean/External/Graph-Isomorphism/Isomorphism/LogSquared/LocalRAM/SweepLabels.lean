module

public import Isomorphism.LogSquared.LocalRAM.SweepClasses

@[expose] public section

/-! # Choosing canonical class names and grouping the late rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead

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

private theorem move_value {p : Rows.Panel} [Finite p.G]
    {φ : ℝ} {S : Schedule p.x.P φ} (D : Presented.Classes (x := p.x) S)
    (g : p.Q) (a : Fin p.k) :
    (if (D.labels.name a).val = a.val then (D.labels.name (p.x.P.rows g a)).val else a.val) =
      (D.joined.P.rows g a).val := by
  change _ = (if D.labels.name a = a then D.labels.name (p.x.P.rows g a) else a).val
  simp only [Fin.val_inj]
  split <;> rfl

structure Half (r : ℕ) where
  x : Visit r
  main : GI.CFSG
  A : (x.R.presented true).Side
  aligned : x.R.Aligned true A

namespace Half

variable {r : ℕ} (b : Half r)

abbrev side : Rows.LateSide := ⟨b.x.row.original true,b.A⟩
abbrev D := b.x.R.classes b.main.factors b.main.outer_estimates (b.x.s.contains b.x.w) b.A b.aligned
abbrev p : Rows.Panel := {b.side.p with x := b.D.joined}

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {b : α → Half r}
    (h : ReadSide Γ (fun i => (b i).side))
include h

theorem label (a : ∀ i, (b i).side.Row) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((b i).D.labels.name (a i)).val) := by
  let n := fun i => (b i).p.k
  have test := Classes.same (h.liftFin n) (fun z => a z.1) Sigma.snd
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
  exact move_value (p := (b i).side.p) (b i).D (g i) (a i)

theorem joined : Rows.Panel.Known Γ (fun i => (b i).p) :=
  groupedData (p := fun i => (b i).side.p)
    (fun i => (b i).D) h.panel
    (fun {_ _ e} inc => label (b := fun j => b (e j)) (Classes.weaken h inc))
    (fun {_ _ e} inc => move (b := fun j => b (e j)) (Classes.weaken h inc))

theorem cuts :
    Rows.Panel.Cuts Γ (p := fun i => (b i).side.p) (fun i => (b i).D.cuts) := by
  refine ⟨h.panel,?_⟩
  intro β Δ e inc a ha
  exact (Classes.weaken h inc).chosen heightOperations a ha

end Half

end GI.LogSquared.Wide.Wire.Sweep
end
