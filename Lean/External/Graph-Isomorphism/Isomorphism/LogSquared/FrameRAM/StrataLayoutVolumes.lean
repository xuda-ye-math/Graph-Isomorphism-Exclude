module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutCapacity

@[expose] public section

/-! # Bounding each displayed alphabet without multiplying across positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
namespace Board
variable (q : Board)

theorem sites : q.d.sites.rows.length ≤ q.W := by
  rw [length_card,Nat.card_eq_fintype_card]
  exact (active_count q.d.b).trans ((Nat.le_add_left _ _).trans q.total)

theorem retained : q.s.sites.rows.length ≤ q.W := by
  let _ := Fintype.ofFinite q.s.J
  rw [length_card,Nat.card_eq_fintype_card]
  exact (supported_count q.s.B).trans ((Nat.le_add_right _ _).trans q.total)

theorem positions (j : q.d.I) : (q.d.labels j).rows.length ≤ alphabet q.r q.W :=
  clog_bound _ ((q.d.b j).order_bound.trans (alphabet_large q.r q.W))

theorem inherited_width : q.r ≤ scanReserve q.r q.W threshold :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans alphabet_vectors

theorem paired (j : q.d.I) : Small (alphabet q.r q.W) (q.d.inherited j) :=
  let h := (q.d.b j).width_le.trans q.inherited_width
  ⟨q.positions j,vectors_bound _ h,forms_bound _ h⟩

theorem names (j : q.d.I) :
    (q.d.names j).rows.length ≤ alphabet q.r q.W ∧
      (q.d.tests j).rows.length ≤ alphabet q.r q.W := by
  have h := (q.d.b j).tag.pair.width.le.trans
    ((q.d.b j).active_bound.trans (alphabet_vectors (W := q.W)))
  exact ⟨vectors_bound _ h,forms_bound _ h⟩

theorem old (j : q.s.J) : Small (alphabet q.r q.W) (q.s.atSite j) :=
  let g := q.s.B j.val
  let h := g.fits.trans q.inherited_width
  ⟨(faithful_bound (q.s.labels j) g.ρ g.faithful g.fits).trans
    (Nat.pow_le_pow_right (by decide) (alphabet_mat q.r q.W)),
    vectors_bound _ h,forms_bound _ h⟩

theorem cutoff (cap : q.u ≤ q.r*q.W) :
    (activeLimits q.d.b threshold).M + 1 ≤ scanReserve q.r q.W threshold :=
  reserve_cut q.pos le_rfl cap ((full_amount_le q.d.b).trans (Nat.mul_le_mul_left _ q.score))
    le_rfl

theorem labels :
    q.degree + 1 ≤ q.W*alphabet q.r q.W + (q.W*alphabet q.r q.W + 1) + 1 := by
  have x := front_bound q.target q.sites q.positions
  have y := front_bound q.s.order q.retained (R := alphabet q.r q.W) (fun j => (q.old j).order)
  have m : q.target.tail.rows.length = q.s.order.degree := List.length_finRange
  exact Nat.add_le_add (Nat.add_le_add x
    (m.le.trans (Nat.add_le_add y (singleton q.s.order).le))) le_rfl

end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
