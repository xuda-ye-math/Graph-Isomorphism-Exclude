module

public import Isomorphism.First.Quartic.Ordinary.RowClass.Names

@[expose] public section

/-!
# Visible columns and incidence of a cut window

Changing the row partition of the input does not change its point
action. For an arbitrary list of source elements we only need that
point action in order to compute the new action on names.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Faithful GI.Faithful.Linked
open GI.RAM.Quartic.Aligned.Common (both_word same_image earlier)
open GI.RAM.Quartic.Focus (sameIndex square)

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}
    [∀ i, DecidableEq (p i).G] [∀ i, Finite (p i).G]
    {T : ∀ i, (p i).x.Cuts}
namespace Cuts

variable (h : Cuts Γ T)
include h

theorem images {G : α → Type} [∀ i, Group (G i)] (g : ∀ i, List (G i))
    (π : ∀ i, G i →* (p i).x.P.hull)
    (hg : PermList Γ (fun i => (g i).map ((p i).x.P.value.comp (π i)))) :
    PermList Γ (fun i => (g i).map ((T i).action.comp (π i))) := by
  let n := fun i => (g i).length
  let v := fun i => ⇑((p i).x.P.value.comp (π i))
  have hw := Atom.Probe.entries (l := g) (f := v) hg h.panel.marks
  have hn := Atom.Probe.count (l := g) (f := v) hg
  exact Atom.Probe.mapTables (l := g) (n := fun i => (p i).n)
    (fun i => (T i).action.comp (π i)) hn
    ((h.liftFin n).action (fun j => π j.1 ((g j.1).get j.2)) hw)

theorem incidence :
    Word Γ (fun i => (List.ofFn fun j => List.ofFn
      (fun y => decide ((p i).x.P.owner y = j) && (T i).window.active y)).flatten) := by
  let k := fun i => (p i).k
  let n := fun z : Σ i, Fin (k i) => (p z.1).n
  apply square h.panel.rows h.panel.marks
  have v := (h.liftFin k).liftFin n
  have hi := Num.finIndex (Γ.bindFin k) n
  have ho := sameIndex (Γ := (Γ.bindFin k).bindFin n) (i := fun z => (p z.1.1).x.P.owner z.2) (j := fun z => z.1.2)
    (v.panel.owner Sigma.snd hi) ((Num.finIndex Γ k).liftFin n)
  apply (bit_and ho (v.active Sigma.snd hi)).congr
  intro z
  simp only [Bool.and_eq_true,decide_eq_true_eq]

end Cuts
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial.Half

open GI.RAM

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {b : α → Half r}
    (h : Rows.LateSide.Given Γ (fun i => (b i).side))
include h

theorem cuts :
    Rows.Panel.Cuts Γ (p := fun i => (b i).side.p) (fun i => (b i).D.cuts) := by
  refine ⟨h.panel,?_⟩
  intro β Δ e inc a ha
  exact (h.weaken inc).chosen Layers.heightOperations a ha

end GI.Quartic.OrdinaryRAM.Regular.RowTrial.Half

