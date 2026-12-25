module

public import Isomorphism.LogSquared.LocalRAM.RowSlot

@[expose] public section

/-!
# Selecting the retained copies without a global enumeration

Flags compare the local row with the entire original frame. The
null and residual lists refer to the ungrouped side, and the
selection keeps exactly the copies required by the semantic join.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM.Regular

open GI.RAM.First.Quartic.Inflation.Affine.Height GI.Height.Alignment
open GI.RAM.First.Quartic.LabelScheme (bit_forall)

structure ReadSide {α : Type} (Γ : Formula.Context α) (r : α → LateSide) : Prop where
  origin : Observation Γ (fun i => (r i).x)
  panel : Panel.Known Γ (fun i => (r i).p)

namespace ReadSide

variable {α : Type} {Γ : Formula.Context α} {r : α → LateSide} (h : ReadSide Γ r)

include h

theorem liftFin (n : α → ℕ) : ReadSide (Γ.bindFin n) (fun z => r z.1) :=
  ⟨h.origin.liftFin n,h.panel.liftFin n⟩

variable (o : Operations) (a : ∀ i, (r i).Row) (ha : Num Γ (fun i => (a i).val))

include ha

theorem nulls : PermList Γ (fun i => ((r i).nulls (a i)).map (r i).covers) :=
  h.panel.null_node a ha

include o

theorem flag : Num Γ (fun i => bit ((r i).flags (a i) = true)) := by
  have hj := h.panel.row_height a ha o
  have hm := h.panel.row_weight a ha
  apply (Weight.marked h.origin.data.given h.origin.pointwise o hj hm).congr
  intro i
  exact congrArg (fun b => bit (b = true)) ((r i).flag_eq (a i))

theorem residuals : PermList Γ (fun i => ((r i).residuals (a i)).map (r i).covers) :=
  h.panel.residual o (h.origin.cutoff o a ha)

theorem retained : PermList Γ (fun i => ((r i).retained (a i)).map (r i).covers) := by
  apply (Word.iteEq (h.flag o a ha) (Num.const _ 1) (h.residuals o a ha)
    (PermList.empty (fun i => (r i).p.m))).congr
  intro i
  simp only [LateSide.retained,Copies.keep,bit_eq]
  by_cases he : (r i).flags (a i) = true
  · erw [ite_eq_left he,ite_eq_left he]
  erw [ite_eq_right he,ite_eq_right he,List.map_nil]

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

end ReadSide

end Bilateral
end GI.LogSquared.Wide.Wire
end
