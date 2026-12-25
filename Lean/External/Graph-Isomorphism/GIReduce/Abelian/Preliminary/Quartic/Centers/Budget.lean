module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Extension
public import GITheory.Abelian.Preliminary.Charges

@[expose] public section

/-!
# Prices of one residual center row

The new abelian kernel can increase height by one. The strict
large-factor inequality removes more than two thirds of the mass.
The loss in logarithmic mass pays for the entire extra level.
-/

namespace GI.Abelian.Preliminary.Centers

open GI.Height Subgroup

variable {G : Type} [Group G] [Finite G] (E : Subgroup G) [E.Normal]

theorem mass_eq : mass (target E) = mass (G ⧸ E) + mass (center E) := by
  rw [mass.quotient (residual E).ker,← mass.congr (kernelEquiv E),
    mass.congr (factorEquiv E),add_comm]

omit [Finite G] in
theorem card_eq : Nat.card (target E) = Nat.card (G ⧸ E) * Nat.card (center E) := by
  rw [card_eq_card_quotient_mul_card_subgroup (residual E).ker,
    ← Nat.card_congr (kernelEquiv E).toEquiv,Nat.card_congr (factorEquiv E).toEquiv]

theorem card_le : Nat.card (target E) ≤ Nat.card G :=
  (card_eq E).le.trans ((Nat.mul_le_mul_left _ (Subgroup.card_le_card_group (center E))).trans_eq
    (card_eq_card_quotient_mul_card_subgroup E).symm)

theorem height_le : height (target E) ≤ 1 + height G := by
  have h : height (center E) ≤ 1 := height.le_iff.mpr At.abelian
  apply le_trans (height.extension (residual E).ker)
  rw [← height.congr (kernelEquiv E),height.congr (factorEquiv E)]
  exact Nat.add_le_add h (height.quotient E)

theorem third (ha : Heavy.Accept E) : 3 * mass (target E) < mass G := by
  have := ha.strict
  rw [mass_eq,Heavy.Accept.split E]
  omega

theorem potential_le (ha : Heavy.Accept E) (hn : Nontrivial (target E)) :
    potential (target E) ≤ potential G := by
  have h : (2:ℝ) * (mass (target E) : ℝ) ≤ (mass G : ℝ) := by
    exact_mod_cast (show 2 * mass (target E) ≤ mass G by have := third E ha; omega)
  have hp : 0 < (mass (target E) : ℝ) := by exact_mod_cast mass.pos _
  have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (mul_pos (by norm_num) hp) h
  rw [Real.logb_mul (by norm_num) hp.ne',Real.logb_self_eq_one (by norm_num)] at ht
  have hh : (height (target E) : ℝ) ≤ 1 + (height G : ℝ) := by exact_mod_cast height_le E
  unfold potential
  linarith

variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    (F : ∀ i, Subgroup (K i)) [∀ i, (F i).Normal]

theorem peak_bound (ha : ∀ i, Heavy.Accept (F i)) :
    peak (fun i => row F i ⧸ rowDiag F i) ≤ peak K :=
  peak_le _ (peak_nonneg K) fun i hn => (potential_le (F i) (ha i) hn).trans (part_le K i)

theorem total_eq :
    total (fun i => mass (row F i ⧸ rowDiag F i)) =
      total (fun i => mass (K i ⧸ F i)) + total (fun i => mass (center (F i))) := by
  rw [total,total,total,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => mass_eq (F i)

theorem combined {v : I → ℕ} {c : ℕ} (bound : Simple.OuterOrder.{0} c) (hc : c ≤ GI.CFSG.Scale.window)
    (p : ∀ i, Admissible (K i) (v i)) (ha : ∀ i, Heavy.Accept (F i)) :
    total (fun i => mass (K i ⧸ F i)) + total (fun i => mass (row F i ⧸ rowDiag F i)) ≤
      GI.CFSG.Scale.ledger * total v := by
  rw [total_eq]
  have h := doubled hc (large_ledger bound p ha).1
  omega

end GI.Abelian.Preliminary.Centers
