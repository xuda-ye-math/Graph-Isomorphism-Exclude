module

public import Isomorphism.LogSquared.LocalRAM.RankShape
public import Isomorphism.First.Quartic.Ordinary.RowRank.Width

@[expose] public section

/-! # The iteration count and storage bound use only visible dimensions -/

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
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Linked.Presented.Side

namespace Rank

namespace Run

variable {r : ℕ} (x : Run r)

abbrev fuel := Iteration.fuel x.layout.s x.layout.n
abbrev limit := 71 * (x.header.length + x.layout.s + x.layout.n + 2)^5 + 2

theorem short (t : x.Progress) : (x.wire.tagged t).length ≤ x.limit := by
  have h := QuarticJoined.data_bound x.header x.A x.B x.u
  have b := QuarticJoined.ready_bound x.header.length x.layout.s x.layout.n
  cases t with
  | inl y =>
    cases y with
    | none => exact Nat.le_add_left 2 _
    | some z => exact Nat.add_le_add_right ((h.ready z).trans b) 2
  | inr z => exact Nat.add_le_add ((h.packet z).trans b) (by decide : 1 ≤ 2)

end Run

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}
    (h : Row.LongBasis Γ (fun i => (x i).row))
include h

omit h in
theorem num_power {m : α → ℕ} (v : Num Γ m) (n : ℕ) :
    Num Γ (fun i => (m i)^n) := by
  induction n with
  | zero => exact (Num.const Γ 1).congr fun _ => (pow_zero _).symm
  | succ k ih => exact (ih.mul v).congr fun _ => (pow_succ _ _).symm

theorem fuel : Num Γ (fun i => (x i).fuel) := by
  have w := width (x := fun i => (x i).toVisit) h
  exact (num_power (w.add w) 2).add (Num.const _ 1)

theorem limit : Num Γ (fun i => (x i).limit) := by
  have k := h.panel
  have f := (((header_word (x := x) h).length.add k.topDegree).add k.marks).add (Num.const _ 2)
  exact ((Num.const _ 71).mul (num_power f 5)).add (Num.const _ 2)

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
