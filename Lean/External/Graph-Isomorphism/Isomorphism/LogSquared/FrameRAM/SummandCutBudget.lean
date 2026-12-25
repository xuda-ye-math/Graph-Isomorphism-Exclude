module

public import Isomorphism.LogSquared.FrameRAM.SummandCutTails
public import Isomorphism.LogSquared.FrameRAM.PassiveMeter
public import GIReduce.LogSquared.Positions.TreePassiveRoundRootProduct

@[expose] public section

/-! # Pay both socle passes and the coset search from the original unary budget -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.RadicalFree GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Division
variable {t W B j r b : ℕ}

def cost (j : ℕ) := indexRate (radiusRate^j) (dropRate 512) * roundSize j

theorem power {x k : ℕ} (hx : x ≤ k * B) (hb : 2^B ≤ b) : 2^x ≤ b^k := by
  apply (Nat.pow_le_pow_right (by decide) hx).trans
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hb _

variable (s : Division) (m : Meter t W B j r s.v.profile)
include m

theorem volume (hb : 2^B ≤ b) : 2^(s.v.z.r^2) ≤ b^(roundSize j) :=
  power ((Nat.le_add_left _ _).trans m.size) hb

theorem indexBound (main : CFSG) (hb : 2^B ≤ b) : s.group.index ≤ b^(cost j) := by
  let _ : Finite s.v.H := Finite.of_injective _ s.v.faithful
  let _ : ∀ i, Finite (s.v.axes.E i) := s.v.v.P.fields
  let _ : Group.IsSolvable s.q.ker := by
    rw [q,MatrixImage.ker]
    exact MatrixImage.radical s.v s.hs s.gap
  have h : Nat.clog 2 s.group.index ≤
      indexRate (radiusRate^j) (dropRate 512) * s.v.v.P.widthSum :=
    Passive.selected_price s.q (MatrixImage.onto s.v) s.P s.v.axes s.v.z.t main
      (m.toRound.absolute s.gap) s.v.v.P.width s.table 512
      (MatrixImage.free s.v s.hs s.gap) m.panel.window.threshold m.panel.fits
  refine (Nat.le_pow_clog (by decide : 1 < 2) _).trans (power (h.trans ?_) hb)
  rw [cost,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans m.size)

end Division

namespace Division
variable {t W B r b : α → ℕ} {j : ℕ}
    {s : α → Division} (main : CFSG)
    (m : ∀ i, Meter (t i) (W i) (B i) j (r i) (s i).v.profile)
    (hr : Num Γ r) (hb : Num Γ b) (pay : ∀ i, 2^(B i) ≤ b i)
    (d : Equipped Γ (fun i => (s i).v))

include m hr hb pay d in
theorem charged : Read Γ main s :=
  prepare main d (hr.congr fun i => (m i).exact_radius.symm)
    (fun i => (m i).panel.window.positive) (Cap.fixed_power hb (roundSize j))
    (fun i => (s i).volume (m i) (pay i))
end Division

end Summand

end Node

end GI.LogSquared.FrameRAM
end
