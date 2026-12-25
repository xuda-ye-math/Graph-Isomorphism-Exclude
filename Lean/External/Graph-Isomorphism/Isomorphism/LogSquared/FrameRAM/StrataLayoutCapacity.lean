module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutCard

@[expose] public section

/-! # One fixed reserve bounds all local alphabets and both regular lists -/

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

theorem front_bound {I Y : Type} {T : I → Type} (a : RegularOrder T Y)
    {W R : ℕ} (n : a.sites.rows.length ≤ W) (s : ∀ j, (a.labels j).rows.length ≤ R) :
    a.front.rows.length ≤ W*R := by
  simp only [RegularOrder.front, GI.LogSquared.Positions.Mixed.Chart.together,
    List.length_flatMap,List.length_map]
  refine le_trans ?_ (Nat.mul_le_mul_right _ n)
  induction a.sites.rows with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add ih (s j)

def alphabet (r W : ℕ) := 2^(scanReserve r W threshold)

def baseline (p r W : ℕ) :=
  W * alphabet r W + (W * alphabet r W + 1) + 1 + (W + alphabet r W + p + 2)

theorem alphabet_large (r W : ℕ) : 65 * (32*r)^2 ≤ scanReserve r W threshold := by
  unfold scanReserve
  rw [mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)

theorem alphabet_vectors {r W : ℕ} : 32*r ≤ scanReserve r W threshold :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) (32*r)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 65)).trans (alphabet_large r W))

theorem alphabet_mat (r W : ℕ) : r^2 ≤ scanReserve r W threshold :=
  (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left r (by decide : 0 < 32)) 2).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 65)).trans (alphabet_large r W))

variable {r W : ℕ} {α : Type} {Γ : Formula.Context α}
theorem grant {p r W : α → ℕ} (u : Num Γ p) (h : Allowance Γ r W) :
    ∃ n, Num Γ n ∧ ∀ i, baseline (p i) (r i) (W i) ≤ n i := by
  obtain ⟨a,y,w⟩ := h.space
  let k := 2*65*32^2 + (DualAxis.treeRate threshold + 1) + 2
  have z := Cap.fixed_power y k
  have bound (i : α) : alphabet (r i) (W i) ≤ a i ^ k := by
    unfold alphabet scanReserve
    rw [Nat.mul_comm _ (W i + r i^2),pow_mul]
    exact Nat.pow_le_pow_left (w i) k
  have m := h.width.mul z
  refine ⟨_,((m.add (m.add (Num.const Γ 1))).add (Num.const Γ 1)).add
    (((h.width.add z).add u).add (Num.const Γ 2)),?_⟩
  intro i
  unfold baseline
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (bound i))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (bound i)) le_rfl)) le_rfl)
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (bound i)) le_rfl) le_rfl)

end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
