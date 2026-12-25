module

public import Isomorphism.First.Quartic.Ordinary.RowLinks.Side
public import Isomorphism.First.Quartic.Ordinary.RowLinks.Test

@[expose] public section

/-!
# Selecting the rows for the late denominator

For a fixed row, run the inclusion test against all rows of the side.
A selected row contributes its full residual list. In particular this
last filtering step is by selection, not by the initial marking bit.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.LateSide.Given

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height GI.Height.Alignment
open GI.RAM.First.Quartic.LabelScheme (bit_forall)

variable {α : Type} {Γ : Formula.Context α} {r : α → LateSide} (h : Given Γ r)
    (o : Operations) (a : ∀ i, (r i).Row) (ha : Num Γ (fun i => (a i).val))

include h o ha

theorem below (c : ∀ i, (r i).Row) (hc : Num Γ (fun i => (c i).val)) :
    Num Γ (fun i => bit (Copies.below (r i).p.x.P
      (r i).flags (r i).residuals (r i).nulls (a i) (c i) = true)) :=
  Panel.below (fun i => (r i).p) (fun i => (r i).flags) (fun i => (r i).residuals)
    (fun i => (r i).nulls) a c h.panel.degree
    (fun i => (r i).x.source.nulls_eq (r i).A (a i)) (h.retained o a ha)
    (h.retained o c hc) (h.nulls a ha) (h.nulls c hc)

theorem select : Num Γ (fun i => bit ((r i).selected (a i) = true)) := by
  let n := fun i => (r i).p.k
  have hv := (h.liftFin n).below o (fun z => a z.1) (ha.liftFin n)
    Sigma.snd (Num.finIndex Γ n)
  have hw := bit_forall (q := fun i c => ¬ Copies.below (r i).p.x.P
    (r i).flags (r i).residuals (r i).nulls (a i) c = true) h.panel.rows (bit_not hv)
  exact hw.congr fun i => congrArg bit (propext
    ((r i).p.selected_iff (r i).flags (r i).residuals (r i).nulls (a i)))

theorem chosen : PermList Γ (fun i => ((r i).chosen (a i)).map (r i).covers) := by
  apply (Word.iteEq (h.select o a ha) (Num.const _ 1) (h.residuals o a ha)
    (PermList.empty (fun i => (r i).p.m))).congr
  intro i
  simp only [LateSide.chosen,Copies.keep,bit_eq]
  by_cases he : (r i).selected (a i) = true
  · erw [ite_eq_left he,ite_eq_left he]
  erw [ite_eq_right he,ite_eq_right he,List.map_nil]

end GI.Quartic.OrdinaryRAM.Regular.Rows.LateSide.Given

