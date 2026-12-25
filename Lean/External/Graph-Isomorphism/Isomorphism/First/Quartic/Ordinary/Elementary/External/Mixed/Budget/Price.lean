module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Rows

@[expose] public section

/-!
# Computing a mixed row's exact search cutoff

Admissibility bounds the product of the two search factors by the
existing local price. Both factors are positive because the first
mask is nonempty. Each can therefore be evaluated by bounded powering
before we multiply them.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Position.BudgetTest

open GI.Primitive GI.Position.WreathAction

private theorem raw {X : Type} {n t : ℕ} {r : BudgetTest.Row X}
    (hr : Admissible n t r) :
    cap r n t ≤ 2^charge n t := by
  have hn : n ≤ 2^height n := (height_bound n).le
  have hw : 2^t * n ≤ 2^(t + height n) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hn
  have h₁ := (Nat.pow_le_pow_left hw (r.1.card+r.2.1.card)).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add hr.2.1 hr.2.2.1))
  have h₂ := (Nat.pow_le_pow_left hn r.2.2.card).trans
    (Nat.pow_le_pow_right (by positivity) hr.2.2.2)
  refine (Nat.mul_le_mul h₁ h₂).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold charge rowLog
  have e : (t + height n) * (t + 1) + height n * Splitting.budget n =
      height n * (t + (1 + Splitting.budget n)) + t * (t+1) := by ring
  rw [e]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _

variable (c : Batch) (r : c.rowType)

abbrev cutoff := cap r c.listed.length c.x.B.t

theorem length : c.listed.length = c.I.card := by
  rw [Batch.listed, c.x.N.R.listed_length, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem pos (hr : r ∈ c.rowList) : 0 < c.listed.length := by
  have a := (mem_rows c.listed c.x.B.t (c.x.N.R.listed_complete _) r).mp hr
  have p := Finset.card_pos.mpr a.1
  rw [length]
  exact p.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_coe _))

theorem bound (hr : r ∈ c.rowList) (good : c.x.a.Good) : cutoff c r ≤ c.x.a.S.reserve := by
  have a := (mem_rows c.listed c.x.B.t (c.x.N.R.listed_complete _) r).mp hr
  refine (raw a).trans ?_
  rw [length]
  exact (c.x.prices good c.i).2.2

theorem index : (effective c.testMap r).index ≤ cutoff c r := by
  rw [effective_eq]
  have he : c.listed.length = Nat.card c.I := c.x.N.R.listed_length _
  rw [cutoff, cap, he]
  apply index_test
  intro i
  exact (GI.Position.Batches.Context.Corrections.restricted_image
    (D := c.x.N.D) (U := c.U) c.trimMap i).trans
      ((c.x.N.A.trimmed_local c.I i).trans (c.x.N.R.sizes i.val))

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

theorem cutoffNum (h : Surface Γ b) (r : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i))) (ok : ∀ i, r i ∈ (b i).rowList) :
    Num Γ (fun i => cutoff (b i) (r i)) := by
  obtain ⟨p,u,v⟩ := unpack hr
  have n := count h
  obtain ⟨c,size,le⟩ := h.rates.reserve
  have room (i : α) := (bound _ _ (ok i) (h.visible.display.good i)).trans (le i)
  have hn := fun i => pos _ _ (ok i)
  have hw := fun i => Nat.mul_pos (Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := (b i).x.B.t)) (hn i)
  have A := Principal.Grade.power (h.visible.bound.mul n) ((Shown.card p).add (Shown.card u))
    size hw (fun i => (Nat.le_mul_of_pos_right _ (Nat.pow_pos (hn i))).trans (room i))
  have B := Principal.Grade.power n (Shown.card v) size hn
    (fun i => (Nat.le_mul_of_pos_left _ (Nat.pow_pos (hw i))).trans (room i))
  exact A.mul B

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget
