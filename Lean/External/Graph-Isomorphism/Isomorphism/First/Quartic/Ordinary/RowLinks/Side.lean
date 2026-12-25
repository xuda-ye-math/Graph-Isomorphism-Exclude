module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Origin
public import Isomorphism.First.Quartic.Ordinary.RowWeight.Residual
public import GIReduce.Bound.Height.Supported.Generate

@[expose] public section

/-!
# Input lists for one side of the late comparison

The displayed side is the ungrouped projection. Its null lists are the
compressed row kernels. Its residual lists are read at the height of the
original slot minus one. The marking test compares to the original frame,
which may have other slots not visible in the displayed side.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Faithful GI.Faithful.Ordinary GI.Height.Alignment

structure LateSide where
  x : Instance true
  A : (x.source.presented true).Side

namespace LateSide

variable (r : LateSide)

abbrev p := r.x.panel.side r.A
abbrev Row := r.x.source.Row true
abbrev flags := r.x.source.flag r.A
abbrev residuals := r.x.source.residuals r.A
abbrev nulls := r.x.source.nulls r.A
abbrev retained := Copies.keep (P := r.A.presented.P) r.flags r.residuals
abbrev selected := r.x.source.selected r.A
abbrev chosen := Copies.keep (P := r.A.presented.P) r.selected r.residuals
abbrev covers := (r.p.onKernel).act

theorem flag_eq (a : r.Row) :
    mark r.x.F.integerMax (r.p.x.rowRun a).levels (r.p.x.rowWeight a) = r.flags a := rfl

structure Given {α : Type} (Γ : Formula.Context α) (r : α → LateSide) : Prop where
  measured : Measured Γ (fun i => (r i).x)
  panel : Panel.Known Γ (fun i => (r i).p)

namespace Given

variable {α : Type} {Γ : Formula.Context α} {r : α → LateSide} (h : Given Γ r)

include h

theorem liftFin (n : α → ℕ) : Given (Γ.bindFin n) (fun z => r z.1) :=
  ⟨h.measured.liftFin n,h.panel.liftFin n⟩

variable (o : Operations) (a : ∀ i, (r i).Row) (ha : Num Γ (fun i => (a i).val))

include ha

theorem nulls : PermList Γ (fun i => ((r i).nulls (a i)).map (r i).covers) :=
  h.panel.null_node a ha

include o

theorem flag : Num Γ (fun i => bit ((r i).flags (a i) = true)) := by
  have hj := h.panel.row_height a ha o
  have hm := h.panel.row_weight a ha
  apply (Weight.marked h.measured.data.given h.measured.pointwise o hj hm).congr
  intro i
  exact congrArg (fun b => bit (b = true)) ((r i).flag_eq (a i))

theorem residuals : PermList Γ (fun i => ((r i).residuals (a i)).map (r i).covers) :=
  h.panel.residual o (h.measured.cutoff o a ha)

theorem retained : PermList Γ (fun i => ((r i).retained (a i)).map (r i).covers) := by
  apply (Word.iteEq (h.flag o a ha) (Num.const _ 1) (h.residuals o a ha)
    (PermList.empty (fun i => (r i).p.m))).congr
  intro i
  simp only [LateSide.retained,Copies.keep,bit_eq]
  by_cases he : (r i).flags (a i) = true
  · erw [ite_eq_left he,ite_eq_left he]
  erw [ite_eq_right he,ite_eq_right he,List.map_nil]

end Given
end LateSide
end GI.Quartic.OrdinaryRAM.Regular.Rows

