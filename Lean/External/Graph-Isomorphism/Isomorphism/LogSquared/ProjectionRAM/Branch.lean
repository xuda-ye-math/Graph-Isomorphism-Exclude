module

public import Isomorphism.LogSquared.ProjectionRAM.Perfect

@[expose] public section

/-! # Read both tag bits, excluding the zero-width listing case -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead
namespace Site
variable {u : ∀ i, Site (q i)}
open GI.Simple
variable (main : GI.CFSG) (K : GI.LogSquared.Cyclic.Block)

def chiefRow (y : Site x) := Inflation.tag y.mode = [true,true]

theorem rightTag (y : Site x) (h : y.chiefRow) : PerfectStep y.B y.U := by
  unfold chiefRow at h
  revert h
  cases y.mode with
  | chief v _ => exact fun _ => v
  | vector => simp [Inflation.tag]
  | basic m => cases m <;> simp [Inflation.tag]

theorem leftTag (y : Site x) (h : ¬ y.chiefRow) : y.B.VectorLayer y.U := by
  unfold chiefRow at h
  revert h
  cases y.mode with
  | chief => exact fun a => False.elim (a rfl)
  | vector v _ _ => exact fun _ => v
  | basic m =>
    intro _
    cases m with
    | listed hzero =>
      exact False.elim ((GI.SingleExponential.Inflation.width_pos y.hu).not_ge hzero)
    | linear _ v => exact v

theorem tagBit {D : ℕ} {J : TopBase D} {B U : Slice J} (m : Mode 0 B U) (w : Bits) :
    (if (Inflation.tag m ++ w).headD false then
       if ((Inflation.tag m ++ w).drop 1).headD false then ones 1 else ones 0
     else ones 0) = ones (bit (Inflation.tag m = [true,true])) := by
  cases m with
  | chief => simp [Inflation.tag,bit]
  | vector => simp [Inflation.tag,bit]
  | basic m => cases m <;> simp [Inflation.tag,bit]

theorem flag (h : Read Γ u) : Num Γ (fun i => bit (u i).chiefRow) := by
  have v := h.row.drop (Num.const Γ 1)
  apply Word.congr (h.row.iteTop (v.iteTop (Num.const Γ 1) (Num.const Γ 0)) (Num.const Γ 0))
  intro i
  exact tagBit (u i).mode _

end Site

end GI.LogSquared.ProjectionRAM
end
