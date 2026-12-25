module

public import GITheory.Group.Height.Outer.Geck.Triangular.Axis
public import GITheory.Group.Height.Outer.Geck.Triangular.Generators

@[expose] public section

/-!
# Degrees and simple root spaces of the adjoint matrix algebra

Project a triangular expression to a single matrix degree. Its three
summands give the zero, positive and negative alternatives. On a
positive simple axis, the only surviving term is the simple generator.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K] {A : Mat b K} {μ : M}
    (hm : ∀ i j : b.support, i ≠ j → ⁅GeckConstruction.e i,GeckConstruction.f j⁆ = 0)

include hm

theorem homogeneous_of_generators {W : Submodule K (Mat b K)}
    (ha : A ∈ adjoint b K) (hd : Homogeneous μ A)
    (hh : ∀ i, 0 = μ → H K i ∈ W)
    (he : ∀ w i, degreeSum b w i = μ → nested (E K) w i ∈ W)
    (hf : ∀ w i, -degreeSum b w i = μ → nested (F K) w i ∈ W) :
    A ∈ W := by
  change A ∈ (adjoint b K).toSubmodule at ha
  rw [triangular_of_integral b K hm] at ha
  rw [← hd.piece_eq]
  obtain ⟨v,hv,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨d,hd',x,hx,rfl⟩ := Submodule.mem_sup.mp hv
  rw [piece_add,piece_add]
  refine W.add_mem (W.add_mem (piece_of_span ?_ hd') (piece_of_span ?_ hx))
    (piece_of_span ?_ hy)
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,H_degree i,hh i⟩
  · rintro _ ⟨w,i,rfl⟩
    exact ⟨_,positive_nested w i,he w i⟩
  · rintro _ ⟨w,i,rfl⟩
    exact ⟨_,negative_nested w i,hf w i⟩

theorem adjoint_sign_of_integral (ha : A ∈ adjoint b K) (hd : Homogeneous μ A) (hn : A ≠ 0) :
    μ ∈ rootCone b ∨ -μ ∈ rootCone b := by
  by_contra! h
  refine hn ((Submodule.mem_bot K).mp (homogeneous_of_generators hm ha hd ?_ ?_ ?_))
  · rintro _ rfl
    exact (h.1 (rootCone b).zero_mem).elim
  · rintro w i rfl
    exact (h.1 (degreeSum_mem w i)).elim
  · rintro w i rfl
    exact (h.2 (by rw [neg_neg]; exact degreeSum_mem w i)).elim

theorem adjoint_simple_of_integral {i : b.support} {n : ℕ}
    (ha : A ∈ adjoint b K) (hd : Homogeneous (n • P.root i) A) (hn : A ≠ 0) (hp : 0 < n) :
    n = 1 ∧ ∃ c : K, A = c • E K i := by
  have ht : height b (n • P.root i) = n := by
    rw [height_nsmul b (root_span P i),height_simple,mul_one]
  have hg (W : Submodule K (Mat b K)) (hw : n = 1 → E K i ∈ W) : A ∈ W := by
    refine homogeneous_of_generators hm ha hd ?_ ?_ ?_
    · intro j h
      rw [← h,height_zero] at ht
      omega
    · intro w j h
      have haxis (k : b.support) (hk : k ≠ i) : coord b (degreeSum b w j) k = 0 := by
        rw [h,← Nat.cast_smul_eq_nsmul ℤ,coord_zsmul b (root_span P i),coord_simple]
        simp [hk.symm]
      rcases nested_axis (E K) i w j haxis with hz|⟨rfl,rfl⟩
      · rw [hz]; exact W.zero_mem
      · apply hw
        rw [← h,degreeSum,height_simple] at ht
        omega
    · intro w j h
      rw [← h,height_neg b (cone_span (degreeSum_mem w j)),height_degreeSum] at ht
      omega
  have he : n = 1 := by
    by_contra h
    exact hn ((Submodule.mem_bot K).mp (hg ⊥ (fun h' => (h h').elim)))
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (hg (Submodule.span K {E K i}) (fun _ => Submodule.subset_span rfl))
  exact ⟨he,c,hc.symm⟩

end GI.Geck.Bruhat
