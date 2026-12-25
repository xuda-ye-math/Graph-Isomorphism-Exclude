module

public import GIReduce.Bound.Prime.Trials

@[expose] public section

/-!
# Detecting a prime-order quotient inside any normal interval

Choose an upper generator outside the kernel of such a quotient.
Failure of all trials forces its prime power and every scalar relation
to hold modulo the lower endpoint. Its line is then normal and spans
the whole section, whose order is at most the cover degree.
-/

namespace GI.Faithful.Layer.Slice

open GI.ChiefStep GI.Faithful.PrimeStep Subgroup

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

def NoPrime : Prop := ∀ M : Subgroup J.cover.group, ∀ _ : M.Normal,
  B.group ≤ M → M < U.group → ¬ (Nat.card (sectionGroup M U.group)).Prime

theorem small_of_prime (hf : B.splitAt U = none)
    {M : Subgroup J.cover.group} [M.Normal] (hl : B.group ≤ M) (hh : M < U.group)
    (hp : (Nat.card (sectionGroup M U.group)).Prime) :
    Nat.card (B.factor U) ≤ J.degree := by
  obtain ⟨u,hu,hn⟩ : ∃ u ∈ U.gens, u ∉ M := by
    by_contra! h
    apply hh.not_ge
    rw [← U.generated,listGroup,closure_le]
    exact fun _ hg => h _ hg
  have hu' : u ∈ U.group := U.generated ▸ subset_closure hu
  let p := Nat.card (sectionGroup M U.group)
  have hdeg : p ≤ J.degree := small_prime hp
  have hpow : u ^ p ∈ B.group :=
    B.forced U hf hl hh (U.trials_power hu hdeg) (PrimeStep.powers hu')
  let q := QuotientGroup.mk' B.group
  have hq : q.ker = B.group := QuotientGroup.ker_mk' _
  have hline : (zpowers (q u)).Normal := by
    apply normal_line (J.cover.generators.map q)
    · rw [listGroup_map,J.cover.generated,Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
    intro y hy
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hy
    obtain ⟨k,hk,hm⟩ := conjugates hp hu' hn g
    have hb := B.forced U hf hl hh (U.trials_difference hu hg hk) hm
    refine ⟨k,?_⟩
    rw [← map_inv,← map_mul,← map_mul,← map_pow]
    exact QuotientGroup.eq_iff_div_mem.mpr hb
  have hle : B.factor U ≤ zpowers (q u) := by
    apply map_le_iff_le_comap.mpr
    apply (B.spans_trial U hf (U.trials_contains hu) hu' (fun h => hn (hl h))).trans
    exact B.grow_le (hq.ge.trans (q.ker_le_comap _)) (mem_zpowers _)
  have hpq : q u ^ p = 1 := by
    rw [← map_pow,← MonoidHom.mem_ker,hq]
    exact hpow
  apply le_trans (Nat.card_le_card_of_injective (Subgroup.inclusion hle)
    (Subgroup.inclusion_injective hle))
  rw [Nat.card_zpowers]
  exact (Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hpq)).trans hdeg

theorem noPrime_of_large (h : B.group ≤ U.group) (hf : B.splitAt U = none)
    (hw : J.degree < B.width U) : B.NoPrime U := by
  rw [B.width_eq U h] at hw
  intro M hn hl hh hp
  exact hw.not_ge (B.small_of_prime U hf hl hh hp)

end GI.Faithful.Layer.Slice
