module

public import GIReduce.Bound.Inflation.Context

@[expose] public section

/-!
# Width and order bounds for a perfect step

The number of simple factors is bounded by the logarithm of the
original quotient order. An alternating group on at least seven
letters embeds in Sym d only when it has at most d letters.
-/

namespace GI.Faithful.Layer.PerfectStep

open GI.Simple GI.Tables.Fixed GI.Tables.Fixed.Joint

variable {d : ℕ} {J : TopBase d} {B U : Slice J} (w : PerfectStep B U)

include w in
theorem order_le : Nat.card (B.factor U) ≤ Nat.card J.cover.denote := by
  apply le_trans (B.factor U).card_le_card_group
  let f := J.cover.descend B.cover.project (w.above.trans B.cover.ker_project.ge)
  apply Nat.card_le_card_of_surjective f
  intro y
  obtain ⟨g,rfl⟩ := B.cover.project_surjective y
  exact ⟨J.cover.project g,rfl⟩

include w in
theorem count_le {T : Type} [Group T] [Nontrivial T] [Finite T] {b : ℕ}
    (e : B.factor U ≃* (Fin b → T)) (he : J.cyclicLifts = []) : b ≤ J.logIndex := by
  have hu := w.order_le
  rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin] at hu
  have ht : 2^b ≤ Nat.card J.cover.denote :=
    (Nat.pow_le_pow_left (Finite.one_lt_card (α := T)) b).trans hu
  rw [TopBase.logIndex,← Subgroup.index_eq_card,← TopBase.cyclicIndex_eq,J.empty_index he,
    TopBase.order_eq]
  have hh := Nat.clog_mono_right 2 ht
  rwa [Nat.clog_pow _ _ (by decide)] at hh

variable (v : w.context.Seed) {a : ℕ} (hd : 5 ≤ d)

include hd in
theorem letter_bound {n : ℕ} (hn : 7 ≤ n) (f : v.T ≃* alternatingGroup (Fin n)) : n ≤ d := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨g,hg⟩ := w.embeds_seed v
  have he := Nat.card_le_card_of_injective g hg
  have h₂ := two_mul_nat_card_alternatingGroup (α := Fin n)
  rw [Nat.card_congr f.toEquiv,Nat.card_perm,Nat.card_fin] at he
  rw [Nat.card_perm,Nat.card_fin] at h₂
  by_contra! hv
  have h₃ := Nat.factorial_le hv
  rw [Nat.factorial_succ] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 2 < d+1 by omega) (Nat.factorial_pos d)
  omega

theorem large_alternating (bound : ExceptionalOrder.{0} d a)
    (h : (Scales.mk d).P ^ sparseExponent a 0 < v.order) : NaturalAlternating v.T := by
  rw [v.exact_order] at h
  exact by_contra fun hn => h.not_ge (bound.small (w.embeds_seed v) hn)

theorem large_nine (h : (Scales.mk d).P ^ sparseExponent a 0 < v.order)
    {n : ℕ} (f : v.T ≃* alternatingGroup (Fin n)) : 9 ≤ n := by
  have hc := Nat.card_le_card_of_injective _ ((alternatingGroup (Fin n)).subtype_injective.comp
    f.injective)
  rw [Nat.card_perm,Nat.card_fin] at hc
  by_contra! hn
  have ht := hc.trans (Nat.factorial_le (show n ≤ 8 by omega))
  have hp := Nat.pow_le_pow_left (Scales.mk d).two_le_P 16
  have he : 16 ≤ sparseExponent a 0 := by unfold sparseExponent; omega
  exact (h.trans_eq v.exact_order).not_ge (ht.trans ((by decide : (8 : ℕ).factorial ≤ 2 ^ 16).trans
    (hp.trans (Nat.pow_le_pow_right (Scales.mk d).P_pos he))))

end GI.Faithful.Layer.PerfectStep
