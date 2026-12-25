module

public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitData
public import GITheory.Group.Height.Outer.Geck.Line.Support
public import GITheory.Group.Height.Outer.Geck.Triangular.Unipotent

@[expose] public section

/-!
# Strictly triangular support in the split group

Every allowed set of roots whose heights lie in an additively
closed set generates matrices supported on those height shifts.
The positive group is unipotent, and its intersection with the
negative group is trivial.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} [Fintype ι] [P.IsReduced] {K : Type*} [Field K]

theorem split_height_support {R : ι → Prop} {S : Set ℤ}
    (hs : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hr : ∀ i, R i → b.height i ∈ S) {g : Rep b K}
    (hg : g ∈ ⨆ i, ⨆ _ : R i, (frame b K i).root)
    (i j : Index b) (he : (matrix g - 1) i j ≠ 0) :
    height b (weight b i) - height b (weight b j) ∈ S := by
  let C := {x : M | x ∈ P.rootSpan ℤ ∧ height b x ∈ S}
  have hc : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    exact ⟨Submodule.add_mem _ hx hy,by rw [height_add b hx hy]; exact hs _ hx' _ hy'⟩
  have hu : Supported C g := by
    refine Subgroup.iSup_induction _ (C := Supported C) hg ?_ Supported.one (fun _ _ a d => a.mul d hc)
    intro r x hx
    refine Subgroup.iSup_induction _ (C := Supported C) hx ?_ Supported.one (fun _ _ a d => a.mul d hc)
    rintro hp _ ⟨a,rfl⟩
    exact (frame b K r).support_of_closed hc ⟨root_span P r,by rw [height_root]; exact hr _ hp⟩ a
  have hw (k : Index b) : weight b k ∈ P.rootSpan ℤ := by
    cases k with
    | inl => exact Submodule.zero_mem _
    | inr r => exact root_span P r
  rw [← height_sub b (hw i) (hw j)]
  exact (hu i j he).2

theorem split_upper {g : Rep b K} (hg : g ∈ (splitDatum b K).U)
    (i j : Index b) (he : (matrix g - 1) i j ≠ 0) :
    height b (weight b j) < height b (weight b i) :=
  sub_pos.mp (split_height_support (R := b.IsPos) (S := {z | 0 < z})
    (fun x hx y hy => add_pos (show 0 < x from hx) (show 0 < y from hy)) (fun _ h => h) hg i j he)

theorem split_lower {g : Rep b K} (hg : g ∈ (splitDatum b K).opposite)
    (i j : Index b) (he : (matrix g - 1) i j ≠ 0) :
    height b (weight b i) < height b (weight b j) := by
  refine sub_neg.mp (split_height_support (R := fun k => ¬ b.IsPos k) (S := {z | z < 0})
    (fun x hx y hy => add_neg (show x < 0 from hx) (show y < 0 from hy)) ?_ hg i j he)
  intro k hk
  have hp : 0 < b.height (P.reflectionPerm k k) := (Base.IsPos.neg_iff_not b k).mpr hk
  rw [← height_root,P.root_reflectionPerm,P.reflection_apply_self,height_neg b (root_span P k),
    height_root] at hp
  exact neg_pos.mp hp

theorem split_disjoint (b : P.Base) (K : Type*) [Field K] :
    Disjoint (splitDatum b K).opposite (splitDatum b K).U := by
  apply Subgroup.disjoint_def.mpr
  intro g hg hu
  apply matrix_injective
  rw [matrix_one,← sub_eq_zero]
  ext i j
  rw [Matrix.zero_apply]
  by_contra he
  exact lt_asymm (split_upper hu i j he) (split_lower hg i j he)

theorem split_isPGroup (b : P.Base) (K : Type*) [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    IsPGroup p (splitDatum b K).U :=
  isPGroup_of_upper (fun _ hg => split_upper hg)

end GI.Geck.Bruhat
