module

public import GITheory.Group.Height.Outer.Geck.Positive.Orbit
public import GITheory.Group.Height.Outer.Geck.Positive.Longest

@[expose] public section

/-!
# Weyl separation of root directions

The sign test recognizes the positive integral multiples of roots.
Two different positive roots can also be separated by a Weyl chamber.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {μ : M} [Finite ι]

theorem sign_iff_direction (h : μ ≠ 0) (hμ : μ ∈ rootCone b) :
    (∀ w : P.weylGroup, w • μ ∈ rootCone b ∨ -(w • μ) ∈ rootCone b) ↔
      ∃ i : ι, b.IsPos i ∧ ∃ n : ℕ, 0 < n ∧ μ = n • P.root i := by
  constructor
  · intro hs
    obtain ⟨w, i, n, hn, he⟩ := to_simple h hμ hs
    have he' : μ = n • P.root (P.weylGroupToPerm w⁻¹ i) := by
      rw [← P.weylGroup_apply_root, ← smul_comm w⁻¹ n, ← he, inv_smul_smul]
    refine ⟨_, ?_, n, hn, he'⟩
    have hp := height_pos hμ h
    rw [he', height_nsmul b (root_span P _), height_root] at hp
    exact pos_of_mul_pos_right hp (Int.natCast_nonneg n)
  · rintro ⟨i, _, n, _, rfl⟩ w
    rw [smul_comm w n, P.weylGroup_apply_root]
    rcases root_sign b (P.weylGroupToPerm w i) with hi | hi
    · exact Or.inl ((rootCone b).nsmul_mem hi n)
    · exact Or.inr (by simpa using (rootCone b).nsmul_mem hi n)

variable [P.IsReduced]

theorem exists_simple_preimage (b : P.Base) (j : ι) :
    ∃ (i : b.support) (w : P.weylGroup), P.weylGroupToPerm w i = j := by
  let p : ι → Prop := fun k => ∃ (i : b.support) (w : P.weylGroup), P.weylGroupToPerm w i = k
  have aux (j k : ι) (hj : p j) : p (P.reflectionPerm k j) := by
    obtain ⟨i, w, rfl⟩ := hj
    exact ⟨i, weylGroup.ofIdx P k * w, by rw [map_mul, Equiv.Perm.mul_apply, ofIdx_perm]⟩
  exact b.induction_reflect j (p := p) (fun i => aux i i)
    (fun i hi => ⟨⟨i, hi⟩, 1, by rw [map_one]; rfl⟩) (fun j k hj _ => aux j k hj)

theorem separate_roots (b : P.Base) {i j : ι} (hne : i ≠ j) :
    ∃ w : P.weylGroup, b.IsPos (P.weylGroupToPerm w i) ∧ ¬b.IsPos (P.weylGroupToPerm w j) := by
  obtain ⟨k, v, hv⟩ := exists_simple_preimage b j
  have hk : P.weylGroupToPerm v⁻¹ j = k := by
    rw [← hv, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  by_cases hi : b.IsPos (P.weylGroupToPerm v⁻¹ i)
  · refine ⟨weylGroup.ofIdx P k * v⁻¹, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ofIdx_perm, hk]
    exact ⟨isPos_reflect k hi (fun he =>
      hne ((P.weylGroupToPerm v⁻¹).injective (he.trans hk.symm))), not_isPos_reflect_self k⟩
  · obtain ⟨w, hw⟩ := exists_weyl_longest b
    refine ⟨w * v⁻¹, ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk, weyl_sign_reversal_iff b hw]
    exact ⟨hi, hw _ (Base.isPos_of_mem_support k.property)⟩

end GI.Geck.Bruhat
