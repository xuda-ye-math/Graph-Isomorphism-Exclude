module

public import Equivalence.Roots

@[expose] public section

/-!
# Comparing a column of the upstream matrix with a row of the local one

If the k-th root lies m steps above the j-th root, its distance to the
bottom is the distance of j plus m. This explains why the two formulas
for the binomial coefficient agree, in all field characteristics.
-/

noncomputable section

namespace GI.Equivalence.Numbering

open RootPairing GI.Geck
open _root_.CFSG.Blueprint.Chevalley
open scoped Classical

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {τ : Tag}
  [Fintype ι] [P.IsReduced] (d : Numbering τ b)
  (i : Fin τ.rank) {K : Type} [Field K]

theorem down (j : ι) (h₁ : d.coord j ≠ Pi.single i 1)
    (h₂ : d.coord j ≠ -Pi.single i 1) :
    P.chainBotCoeff (d.node i) j = stringDown τ i (d.coord j) := by
  have hli : LinearIndependent ℤ ![P.root (d.node i), P.root j] := by
    by_contra h
    rcases IsReduced.eq_or_eq_neg _ _ h with he | he
    · exact h₁ (d.eval_injective (by rw [eval_coord, eval_single, he]))
    · exact h₂ (d.eval_injective (by rw [eval_coord, map_neg, eval_single, he, neg_neg]))
  have key (m : ℕ) : m ≤ P.chainBotCoeff (d.node i) j ↔ m ≤ stringDown τ i (d.coord j) := by
    rw [← P.root_sub_nsmul_mem_range_iff_le_chainBotCoeff hli]
    have he : P.root j - m • P.root (d.node i) =
        d.eval (d.coord j + (-(m : ℤ)) • Pi.single i 1) := by
      rw [map_add, map_smul, eval_single, eval_coord, neg_smul, natCast_zsmul, sub_eq_add_neg]
    rw [he, mem_range_iff, (isRoot_add_smul_single_iff (d.isRoot j) i h₁ h₂).2]
    omega
  exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)

/-- The m-th predecessor of k, so long as it stays on the string. -/
theorem predecessor {m : ℕ} {k : ι} (h : m ≤ P.chainBotCoeff (d.node i) k) :
    d.coord k = d.coord ((prev P (d.node i))^[m] k) + (m : ℤ) • Pi.single i 1 ∧
    P.chainBotCoeff (d.node i) k =
      P.chainBotCoeff (d.node i) ((prev P (d.node i))^[m] k) + m := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hp : 0 < P.chainBotCoeff (d.node i) k := by omega
    have hb := bot_prev hp
    have he : d.coord k = Pi.single i 1 + d.coord (prev P (d.node i) k) := by
      apply d.eval_injective
      rw [eval_coord, map_add, eval_single, eval_coord, ← prev_spec hp]
    obtain ⟨hc, hr⟩ := ih (k := prev P (d.node i) k) (by omega)
    rw [Function.iterate_succ_apply]
    refine ⟨?_, by omega⟩
    rw [he, hc, Nat.cast_succ, add_smul, one_smul]
    abel

/-- Converse for a source distinct from the two roots on the simple axis. -/
theorem displacement {j k : ι} (h₁ : d.coord j ≠ Pi.single i 1)
    (h₂ : d.coord j ≠ -Pi.single i 1) {m : ℕ}
    (he : d.coord k = d.coord j + (m : ℤ) • Pi.single i 1) :
    P.chainBotCoeff (d.node i) k = P.chainBotCoeff (d.node i) j + m := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.cast_zero, zero_smul, add_zero] at he
    rw [d.coord_injective he, add_zero]
  | succ m ih =>
    have key := (isRoot_add_smul_single_iff (d.isRoot j) i h₁ h₂).2
    have htop := (key _).mp (he ▸ d.isRoot k)
    have hv := (key (m : ℤ)).mpr (by omega)
    obtain ⟨l, hl⟩ := d.root_of_coordinates hv
    have hc := d.eval_injective ((d.eval_coord l).trans hl)
    have ha : P.root k = P.root (d.node i) + P.root l := by
      rw [← d.eval_coord k, he, hl, map_add, map_smul, eval_single, map_add, map_smul,
        eval_single, Nat.cast_succ, add_smul, one_smul]
      abel
    rw [bot_of_add ha, ih hc, Nat.add_assoc]

omit [P.IsReduced] in
theorem translate_sum (i : b.support) (a : K) (x : Index b → K) (k : ι) :
    translate i a x k =
    ∑ m ∈ Finset.range 4, ((P.chainBotCoeff i k).choose m : K) * a ^ m *
      x (.inr ((prev P i)^[m] k)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_succ_apply,
    Function.iterate_zero_apply, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    zero_add, Nat.choose_one_right, pow_one, Geck.translate]
  ring

/-- For a basis vector, read each contribution at its destination. -/
theorem translate_column (a : K) (j k : ι)
    (h₁ : d.coord j ≠ Pi.single i 1) (h₂ : d.coord j ≠ -Pi.single i 1) :
    translate (d.node i) a (Pi.single (.inr j) 1) k =
    ∑ m ∈ Finset.range (stringUp τ i (d.coord j) + 1),
      (((stringDown τ i (d.coord j) + m).choose m : K) * a ^ m) *
        if d.coord k = d.coord j + (m : ℤ) • Pi.single i 1 then 1 else 0 := by
  have key := isRoot_add_smul_single_iff (d.isRoot j) i h₁ h₂
  rw [translate_sum]
  symm
  refine (Finset.sum_subset (Finset.range_mono (show stringUp τ i (d.coord j) + 1 ≤ 4 by
    have := key.1; omega)) ?_).trans ?_
  · intro m _ hm
    rw [Finset.mem_range] at hm
    have hne : d.coord k ≠ d.coord j + (m : ℤ) • Pi.single i 1 := by
      intro he
      have := (key.2 _).mp (he ▸ d.isRoot k)
      omega
    rw [ite_eq_right hne, mul_zero]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [← d.down i j h₁ h₂]
    by_cases hm : m ≤ P.chainBotCoeff (d.node i) k
    · obtain ⟨he, hb⟩ := d.predecessor i hm
      rw [he]
      simp only [add_left_inj, d.coord_injective.eq_iff, Pi.single_apply,
        Sum.inr.injEq]
      split
      next h => rw [hb, h]
      next => simp
    · have hn : d.coord k ≠ d.coord j + (m : ℤ) • Pi.single i 1 :=
        fun h => hm ((d.displacement i h₁ h₂ h).symm ▸ Nat.le_add_left _ _)
      rw [ite_eq_right hn, Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]
      simp

/-- The simple axis has no ordinary predecessor contribution. Its two
extra entries occur in the Cartan and positive-simple rows of `step`. -/
theorem translate_axis (a : K) (j k : ι) (hk : k ≠ (d.node i).val)
    (hj : d.coord j = Pi.single i 1 ∨ d.coord j = -Pi.single i 1) :
    Geck.translate (d.node i) a (Pi.single (.inr j) 1) k = if k = j then 1 else 0 := by
  rw [translate_sum, Finset.sum_eq_single 0]
  · simp [Pi.single_apply]
  · intro m _ hm
    by_cases h : m ≤ P.chainBotCoeff (d.node i) k
    · have hn : (prev P (d.node i))^[m] k ≠ j := by
        intro he
        have hc := (d.predecessor i h).1
        rw [he] at hc
        rcases hj with hj | hj
        · have heq : d.coord k = (1 + (m : ℤ)) • Pi.single i 1 := by
            rw [hc, hj, add_smul, one_smul]
          have hs := (isRoot_smul_single_iff i _).mp (heq ▸ d.isRoot k)
          omega
        · have heq : d.coord k = (-1 + (m : ℤ)) • Pi.single i 1 := by
            rw [hc, hj, add_smul, neg_one_smul]
          have hs := (isRoot_smul_single_iff i _).mp (heq ▸ d.isRoot k)
          apply hk
          exact d.coord_injective (by rw [heq, show -1 + (m : ℤ) = 1 by omega, one_smul, coord_node])
      simp [hn]
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
      simp
  · simp

end GI.Equivalence.Numbering
