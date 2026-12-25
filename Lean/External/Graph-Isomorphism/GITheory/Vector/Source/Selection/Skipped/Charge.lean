module

public import GITheory.Vector.Source.Selection.Skipped.Action
public import GITheory.Vector.Source.Selection.Skipped.Factors
public import GITheory.Group.Height.Outer.Order.Basic

@[expose] public section

/-!
# Charging the full family to its selected slots

The permutation image contributes at most 256 bits per selected slot.
For the residual kernel one can use a polynomial bound on outer orders.
Under outer solvability that kernel contributes no nonabelian factors,
giving the sharper logarithmic estimate without an outer-order term.
-/

namespace GI.Vector.Source.Selection.Series

open Permutation

variable {G I : Type} [Group G] [LinearOrder I] (C : Series G I) {A S : Finset I}

noncomputable abbrev slotMass (S : Finset I) :=
  ∏ x : C.Slot S, Simple.minIndex (C.slotType x)

theorem slotMass_eq (S : Finset I) :
    C.slotMass S = ∏ i ∈ S, Simple.minIndex (C.T i) ^ C.r i := by
  rw [slotMass,Fintype.prod_sigma,
    ← Finset.prod_attach S (fun i => Simple.minIndex (C.T i) ^ C.r i),
    Finset.univ_eq_attach]
  apply Finset.prod_congr rfl
  intro i _
  change ∏ _ : Fin (C.r i), Simple.minIndex (C.T i) = _
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem slotMass_lower (S : Finset I) : 2 ^ Nat.card (C.Slot S) ≤ C.slotMass S := by
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod fun x _ => Simple.two_le_minIndex

theorem slotMass_perm (S : Finset I) :
    2 ^ (256 * (Nat.card (C.Slot S) - 1)) ≤ C.slotMass S ^ 256 := by
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left
    ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (C.slotMass_lower S)) _

theorem slotMass_kernel (S : Finset I) {c : ℕ} (outer : Simple.OuterOrder.{0} c) :
    Nat.card (C.quotientAction S).ker ≤ C.slotMass S ^ c := by
  apply (C.quotientAction_ker_card S).trans
  rw [slotMass,← Finset.prod_pow]
  exact Finset.prod_le_prod fun x _ => outer _ _ (Simple.embeds_minIndex _)

theorem slotMass_sdiff (h : S ⊆ A) :
    C.slotMass (A \ S) * C.slotMass S = C.slotMass A := by
  rw [C.slotMass_eq,C.slotMass_eq,C.slotMass_eq,Finset.prod_sdiff h]

variable [Finite G]

theorem skipped_bits (h : C.Greedy A S) :
    ∑ i ∈ A \ S, C.r i * Nat.clog 2 (Simple.minIndex (C.T i)) ≤
      Nat.log 2 (Nat.card (C.quotientAction S).ker) + 256 * (Nat.card (C.Slot S) - 1) := by
  have hb := bits_mono (C.skipped h)
  rw [bits_sum _ C.r (fun i => Simple.minIndex (C.T i)),indices.kernel (C.quotientAction S),
    map_add] at hb
  exact hb.trans (Nat.add_le_add
    ((bits_le_mass _).trans (Height.mass.le_log _)) (bits_le (C.quotientAction S).range))

theorem skipped_product (h : C.Greedy A S) :
    C.slotMass (A \ S) ≤ Nat.card (C.quotientAction S).ker *
      2 ^ (256 * (Nat.card (C.Slot S) - 1)) := by
  rw [C.slotMass_eq]
  apply (product_sum_le_bits _ C.r (fun i => Simple.minIndex (C.T i))).trans
  apply (Nat.pow_le_pow_right (by decide) (C.skipped_bits h)).trans
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 Nat.card_pos.ne')

theorem slot_product (h : C.Greedy A S) {c : ℕ} (outer : Simple.OuterOrder.{0} c) :
    (∏ x : C.Slot A, Simple.minIndex (C.slotType x)) ≤
      (∏ x : C.Slot S, Simple.minIndex (C.slotType x)) ^ (257+c) := by
  change C.slotMass A ≤ C.slotMass S ^ (257+c)
  rw [← C.slotMass_sdiff h.1,show 257+c = (c+256)+1 by omega,pow_succ,pow_add]
  exact Nat.mul_le_mul_right _ ((C.skipped_product h).trans
    (Nat.mul_le_mul (C.slotMass_kernel S outer) (C.slotMass_perm S)))

theorem skipped_log (h : C.Greedy A S) (outer : Simple.OuterSolvable.{0}) :
    ∑ i ∈ A \ S, (C.r i : ℝ) * Real.logb 2 (Simple.minIndex (C.T i)) ≤
      256 * ((Nat.card (C.Slot S) - 1 : ℕ) : ℝ) := by
  have := C.quotientAction_ker_solvable S outer
  exact log_layers (C.quotientAction S) _ C.r (fun i => Simple.minIndex (C.T i))
    (C.skipped h)

theorem slot_product_solvable (h : C.Greedy A S) (outer : Simple.OuterSolvable.{0}) :
    C.slotMass A ≤ C.slotMass S ^ 257 := by
  have := C.quotientAction_ker_solvable S outer
  have hp := product_layers (C.quotientAction S) _ C.r (fun i => Simple.minIndex (C.T i))
    (C.skipped h)
  rw [← C.slotMass_sdiff h.1,pow_succ,C.slotMass_eq (A \ S)]
  exact Nat.mul_le_mul_right _ (hp.trans (C.slotMass_perm S))

end GI.Vector.Source.Selection.Series
