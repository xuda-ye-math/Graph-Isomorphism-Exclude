module

public import GITheory.Group.Height.Outer.Geck.Positive.Chamber

@[expose] public section

/-!
# The longest Weyl element

A right step in a positive simple direction strictly increases the number
of inversions. At the maximum all simple roots, and hence all positive
roots, have negative image. The chamber criterion gives uniqueness.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {u w : P.weylGroup}

theorem weyl_all_neg (b : P.Base)
    (h : ∀ i : b.support, ¬b.IsPos (P.weylGroupToPerm w i)) (j : ι) (hj : b.IsPos j) :
    ¬b.IsPos (P.weylGroupToPerm w j) := by
  rw [← neg_root_mem_iff, ← P.weylGroup_apply_root]
  have hc := (root_mem_iff b j).mpr hj
  refine AddSubmonoid.closure_induction ?_ (by simp) ?_ hc
  · rintro _ ⟨i, hi, rfl⟩
    rw [P.weylGroup_apply_root, neg_root_mem_iff]
    exact h ⟨i, hi⟩
  · intro x y _ _ hx hy
    rw [smul_add, neg_add]
    exact (rootCone b).add_mem hx hy

theorem weyl_sign_reversal_iff (b : P.Base)
    (h : ∀ j, b.IsPos j → ¬b.IsPos (P.weylGroupToPerm w j)) (i : ι) :
    b.IsPos (P.weylGroupToPerm w i) ↔ ¬b.IsPos i := by
  refine ⟨fun hp hi => h i hi hp, fun hi => ?_⟩
  by_contra hn
  exact h _ ((Base.IsPos.neg_iff_not b i).mpr hi) ((weyl_neg_iff b w i).mpr hn)

/-- Number of positive roots with negative image. -/
def inversions (b : P.Base) (w : P.weylGroup) : ℕ :=
  Nat.card {j // b.IsPos j ∧ ¬b.IsPos (P.weylGroupToPerm w j)}

variable [Finite ι] [P.IsReduced]

theorem inversions_lt_mul (i : b.support) (h : b.IsPos (P.weylGroupToPerm w i)) :
    inversions b w < inversions b (w * weylGroup.ofIdx P i) := by
  classical
  let _ := Fintype.ofFinite ι
  let S : P.weylGroup → Type _ := fun v => {j // b.IsPos j ∧ ¬b.IsPos (P.weylGroupToPerm v j)}
  let f : S w → S (w * weylGroup.ofIdx P i) := fun j =>
    ⟨P.reflectionPerm i j, isPos_reflect i j.property.1 (fun he =>
      j.property.2 (by rw [he]; exact h)), by
        rw [map_mul, Equiv.Perm.mul_apply, ofIdx_perm, P.reflectionPerm_self]
        exact j.property.2⟩
  let a : S (w * weylGroup.ofIdx P i) :=
    ⟨i, Base.isPos_of_mem_support i.property, by
      rw [map_mul, Equiv.Perm.mul_apply, ofIdx_perm, weyl_neg_iff]
      exact not_not.mpr h⟩
  unfold inversions
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f ?_ (b := a) ?_
  · intro j k he
    exact Subtype.ext ((P.reflectionPerm i).injective (congrArg Subtype.val he))
  · rintro ⟨j, he⟩
    have he' : P.reflectionPerm i j = i.val := congrArg Subtype.val he
    apply not_isPos_reflect_self i
    rw [← congrArg (P.reflectionPerm i) he', P.reflectionPerm_self]
    exact j.property.1

theorem exists_weyl_longest (b : P.Base) :
    ∃ w : P.weylGroup, ∀ j, b.IsPos j → ¬b.IsPos (P.weylGroupToPerm w j) := by
  classical
  let _ : Finite P.weylGroup := Finite.of_injective _ (weylGroupToPerm_injective b)
  let _ := Fintype.ofFinite P.weylGroup
  obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image (inversions b) Finset.univ_nonempty
  exact ⟨w, weyl_all_neg b fun i hi =>
    (inversions_lt_mul i hi).not_ge (hw _ (Finset.mem_univ _))⟩

theorem weyl_longest_mul (b : P.Base)
    (hu : ∀ j, b.IsPos j → ¬b.IsPos (P.weylGroupToPerm u j))
    (hw : ∀ j, b.IsPos j → ¬b.IsPos (P.weylGroupToPerm w j)) : u * w = 1 := by
  refine weyl_eq_one_of_pos b fun i hi => ?_
  rw [map_mul, Equiv.Perm.mul_apply, weyl_sign_reversal_iff b hu]
  exact hw i hi

theorem weyl_longest_unique (b : P.Base)
    (hu : ∀ j, b.IsPos j → ¬b.IsPos (P.weylGroupToPerm u j))
    (hw : ∀ j, b.IsPos j → ¬b.IsPos (P.weylGroupToPerm w j)) : u = w :=
  mul_right_cancel ((weyl_longest_mul b hu hw).trans (weyl_longest_mul b hw hw).symm)

end GI.Geck.Bruhat

end
