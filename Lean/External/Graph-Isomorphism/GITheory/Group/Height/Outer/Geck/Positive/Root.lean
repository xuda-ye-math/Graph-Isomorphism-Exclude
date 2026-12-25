module

public import GITheory.Group.Height.Outer.Geck.Positive.Cone

@[expose] public section

/-!
# Root signs and positive directions

We identify the roots of the positive cone, record how a simple reflection
acts on them, and separate the direction of a nonzero positive weight by
a simple coroot using the canonical form.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {μ : M}

theorem root_sign (b : P.Base) (i : ι) :
    P.root i ∈ rootCone b ∨ -P.root i ∈ rootCone b :=
  b.root_mem_or_neg_mem i

theorem root_mem_iff (b : P.Base) (i : ι) : P.root i ∈ rootCone b ↔ b.IsPos i := by
  change _ ↔ 0 < b.height i
  rw [← height_root b i]
  refine ⟨fun h => height_pos h (P.ne_zero i), fun hi => ?_⟩
  refine (root_sign b i).resolve_right fun hn => ?_
  have h := height_nonneg hn
  rw [height_neg b (root_span P i)] at h
  omega

theorem neg_root_mem_iff (b : P.Base) (i : ι) : -P.root i ∈ rootCone b ↔ ¬b.IsPos i := by
  rw [← root_mem_iff]
  exact ⟨fun hn hp => P.ne_zero i (cone_antisymm hp hn), (root_sign b i).resolve_left⟩

theorem isPos_reflect [Finite ι] [P.IsReduced] (i : b.support) {j : ι} (hj : b.IsPos j)
    (hne : j ≠ i.val) : b.IsPos (P.reflectionPerm i j) :=
  hj.reflectionPerm i.property hne

theorem not_isPos_reflect_self (i : b.support) : ¬b.IsPos (P.reflectionPerm i i) :=
  fun h => (Base.IsPos.neg_iff_not b i).mp h (Base.isPos_of_mem_support i.property)

/-- A simple reflection permutes the other positive roots. -/
def reflectPos [Finite ι] [P.IsReduced] (i : b.support) :
    Equiv.Perm {j // b.IsPos j ∧ j ≠ i.val} :=
  let f : {j // b.IsPos j ∧ j ≠ i.val} → {j // b.IsPos j ∧ j ≠ i.val} := fun j =>
    ⟨P.reflectionPerm i j, isPos_reflect i j.property.1 j.property.2, fun he =>
      not_isPos_reflect_self i (by
        rw [← congrArg (P.reflectionPerm i) he, P.reflectionPerm_self]
        exact j.property.1)⟩
  let h : Function.Involutive f := fun j => Subtype.ext (P.reflectionPerm_self i j)
  ⟨f, f, h, h⟩

theorem height_lt_span {α β γ : ι} (ha : b.IsPos α) (hb : b.IsPos β)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : P.root γ = m • P.root α + n • P.root β) : b.height α < b.height γ := by
  have hx := (rootCone b).nsmul_mem ((root_mem_iff b α).mpr ha) m
  have hy := (rootCone b).nsmul_mem ((root_mem_iff b β).mpr hb) n
  rw [← height_root b γ, h, height_add b (cone_span hx) (cone_span hy),
    height_nsmul b (root_span P α), height_nsmul b (root_span P β), height_root, height_root]
  exact lt_add_of_le_of_pos (le_mul_of_one_le_left (show 0 ≤ b.height α from ha.le)
    (by omega)) (mul_pos (by omega) hb)

theorem isPos_span {α β γ : ι} (ha : b.IsPos α) (hb : b.IsPos β) (_hne : α ≠ β)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : P.root γ = m • P.root α + n • P.root β) : b.IsPos γ ∧ γ ≠ α := by
  have hs := height_lt_span ha hb hm hn h
  exact ⟨lt_trans ha hs, fun he => hs.ne (congrArg b.height he.symm)⟩

theorem two_mul_form [Fintype ι] (P : RootPairing ι ℤ M N) (μ : M) (i : ι) :
    2 * P.RootForm μ (P.root i) = P.coroot' i μ * norm P i := by
  let B := P.posRootForm ℤ
  change 2 * B.form μ (P.root i) = P.coroot' i μ * B.form (P.root i) (P.root i)
  rw [two_mul, ← eq_sub_iff_add_eq]
  nth_rw 1 [← B.isOrthogonal_reflection i]
  rw [reflection_apply, reflection_apply_self, LinearMap.map_sub₂, LinearMap.map_smul₂,
    smul_eq_mul, map_neg, map_neg, mul_neg, neg_sub_neg]

/-- Every nonzero nonnegative combination of simples pairs positively with
at least one simple coroot. -/
theorem weight_nonzero [Finite ι] (h : μ ≠ 0) (hμ : μ ∈ rootCone b) :
    ∃ i : b.support, 0 < P.coroot' i μ := by
  let _ := Fintype.ofFinite ι
  by_contra! hn
  have ht : ∀ x ∈ rootCone b, P.RootForm μ x ≤ 0 := by
    intro x hx
    refine AddSubmonoid.closure_induction ?_ (by simp) ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      have he := mul_nonpos_of_nonpos_of_nonneg (hn ⟨i, hi⟩) (norm_pos P i).le
      change P.coroot' i μ * norm P i ≤ 0 at he
      rw [← two_mul_form] at he
      omega
    · intro x y _ _ hx' hy'
      rw [map_add]
      exact add_nonpos hx' hy'
  exact (P.rootForm_pos_of_ne_zero (cone_span hμ) h).not_ge (ht μ hμ)

end GI.Geck.Bruhat
