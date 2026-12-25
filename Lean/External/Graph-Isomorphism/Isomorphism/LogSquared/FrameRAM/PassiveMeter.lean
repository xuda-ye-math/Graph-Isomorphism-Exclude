module

public import Isomorphism.LogSquared.FrameRAM.PassivePay
public import GIReduce.LogSquared.Positions.TreeScale

@[expose] public section

/-! # Preserve a readable radius and one fixed exponent per product change -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions

structure Meter (t W B j r : ℕ) (s : Profile) : Prop extends Budgeted t W B j s where
  exact_radius : s.z.r = r
  fits : r ≤ radiusRate^j * s.z.t^8

namespace Meter
variable {s w : Profile} {t W B j r : ℕ}

theorem thin (h : Meter t W B j r s) (d : s.Restricts w) : Meter t W B j r w := by
  have k := h.toBudgeted.thin d
  obtain ⟨J,hJ,rfl⟩ := d
  exact ⟨k,h.exact_radius,h.fits⟩

theorem erase (h : Meter t W B j r s) (d : s.Deletes w) : Meter t W B j r w := by
  have k := h.toBudgeted.erase d
  obtain ⟨D,J,hJ,rfl⟩ := d
  exact ⟨k,h.exact_radius,h.fits⟩

theorem rank (h : Meter t W B j r s) : s.P.rank ≤ roundScan j * B := by
  let S := h.state.some
  have a := S.window.positive
  refine (Nat.le_mul_of_pos_left s.P.rank (Nat.mul_pos a (Nat.succ_pos s.z.t))).trans ?_
  apply (FrameTree.depth_price S.cutoff).trans
  refine (Nat.mul_le_mul_left 2 S.cutoff).trans (le_trans ?_ h.price)
  unfold scanBits
  exact (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

def panel (h : Meter t W B j r s) : PanelState s.p (t^14) s.P :=
  { h.state.some with radius := radiusRate^j, fits := h.exact_radius.le.trans h.fits }

variable {a v : Node}

theorem next (h : Meter t W B j r a.profile) (main : CFSG)
    (g : a.StrictInput) (d : Arrival a v t)
    (hr : v.z.r = nextRadius a.z.r) : Meter t W B (j+1) (nextRadius r) v.profile := by
  have u := h.toBudgeted.next main g d
  refine ⟨u,hr.trans (congrArg nextRadius h.exact_radius),?_⟩
  have hpos : 0 < r := h.panel.window.positive.trans_le h.exact_radius.le
  apply (radius_bounds hpos).2.trans
  rw [pow_succ',mul_assoc,u.score.1,← h.score.1]
  exact Nat.mul_le_mul_left _ h.fits

end Meter

theorem nextRadius_num {r : α → ℕ} (h : Num Γ r) :
    Num Γ (fun i => nextRadius (r i)) :=
  (((Num.const _ 32).mul h).add (Num.const _ widthRate)).add (Num.const _ 1)

end Node

end GI.LogSquared.FrameRAM
end
