module

public import Isomorphism.First.Quartic.Ordinary.RowAgree.Ready

@[expose] public section

/-!
# Projecting the selected rows onto the common subgroup

Selection refers to the original right side. The residual generators
must instead be recomputed in the common action at the same levels.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Height

theorem takeCuts {α : Type} {Γ : Formula.Context α} {p : α → Rows.Panel}
    [∀ i, DecidableEq (p i).G] [∀ i, Finite (p i).G]
    (v : Rows.Panel.Known Γ p) (T : ∀ i, (p i).x.Cuts)
    (a : ∀ i, Fin (p i).k)
    (s : Num Γ (fun i => bit ((T i).select (a i) = true)))
    (t : Num Γ (fun i => (T i).level (a i))) :
    Shown Γ (fun i => (p i).onKernel) (fun i => (T i).generators (a i)) := by
  apply (Word.iteEq s (Num.const Γ 1) (v.residual heightOperations t)
    (PermList.empty (fun i => (p i).m))).congr
  intro i
  simp only [Presented.Cuts.generators,bit_eq]
  by_cases he : (T i).select (a i) = true
  · erw [ite_eq_left he,ite_eq_left he]
  erw [ite_eq_right he,ite_eq_right he,List.map_nil]

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Case r}
    (l : ∀ i, (x i).Ready)
    (hw : Word Γ (fun i => (x i).wire.ready (l i)))
include hw
variable (h : Rows.Measured Γ (fun i => (x i).row))
include h

theorem commonCuts :
    Rows.Panel.Cuts Γ (p := fun i => (x i).host (l i).packet) (fun i => (x i).cuts (l i)) := by
  have hc := host (x := x) l hw h
  have right : Rows.LateSide.Given Γ (fun i => (x i).second.side) :=
    ⟨h,h.right heightOperations⟩
  refine ⟨hc,?_⟩
  intro β Δ e inc a ha
  exact takeCuts (hc.weaken inc) (fun j => (x (e j)).cuts (l (e j))) a
    ((right.weaken inc).select heightOperations a ha)
    ((h.weaken inc).cutoff heightOperations a ha)

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

