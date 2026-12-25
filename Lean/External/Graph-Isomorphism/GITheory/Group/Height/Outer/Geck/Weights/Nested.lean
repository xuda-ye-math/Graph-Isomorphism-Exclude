module

public import GITheory.Group.Height.Outer.Geck.Weights.Simple
public import GITheory.Group.Height.Outer.Geck.Triangular.Nested

@[expose] public section

/-!
# Homogeneous pieces of the adjoint algebra

Taking a single matrix degree preserves the Lie span. A useful
stronger statement also controls the target submodule using just
the generators that can occur in the specified degree.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]

attribute [local instance 100] LieRing.ofAssociativeRing

theorem piece_of_span {s : Set (Mat b K)} {A : Mat b K} {μ : M} {W : Submodule K (Mat b K)}
    (h : ∀ B ∈ s, ∃ ν, Homogeneous ν B ∧ (ν = μ → B ∈ W))
    (ha : A ∈ Submodule.span K s) : piece μ A ∈ W := by
  induction ha using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨ν,hn,he⟩ := h B hB
    by_cases h' : ν = μ
    · rw [← h',hn.piece_eq]
      exact he h'
    rw [hn.piece_zero h']
    exact W.zero_mem
  | zero =>
    have he : piece μ (0 : Mat b K) = 0 := by ext i j; simp [piece_apply]
    rw [he]
    exact W.zero_mem
  | add x y _ _ hx hy => rw [piece_add]; exact W.add_mem hx hy
  | smul c x _ hx => rw [piece_smul]; exact W.smul_mem c hx

variable [Fintype ι]

theorem degree_nested {I : Type*} {X : I → Mat b K}
    (h : ∀ i, ∃ μ, Homogeneous μ (X i)) (w : List I) (i : I) :
    ∃ μ, Homogeneous μ (nested X w i) := by
  induction w with
  | nil => exact h i
  | cons j w hw =>
    obtain ⟨μ,hμ⟩ := h j
    obtain ⟨ν,hν⟩ := hw
    exact ⟨μ+ν,hμ.lie hν⟩

theorem piece_mem_adjoint {A : Mat b K} (ha : A ∈ adjoint b K) (μ : M) :
    piece μ A ∈ adjoint b K := by
  let s : Set (Mat b K) := Set.range (H K) ∪ Set.range (E K) ∪ Set.range (F K)
  let X : s → Mat b K := Subtype.val
  have h : ∀ i, ∃ μ, Homogeneous μ (X i) := by
    rintro ⟨A,(⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩⟩
    · exact ⟨_,H_degree i⟩
    · exact ⟨_,E_degree i⟩
    exact ⟨_,F_degree i⟩
  have he : (adjoint b K).toSubmodule =
      Submodule.span K {y | ∃ w i, nested X w i = y} := by
    rw [← span_nested,show Set.range X = s from Subtype.range_coe]
    rfl
  change A ∈ (adjoint b K).toSubmodule at ha
  rw [he] at ha
  change piece μ A ∈ (adjoint b K).toSubmodule
  apply piece_of_span _ ha
  rintro _ ⟨w,i,rfl⟩
  obtain ⟨ν,hν⟩ := degree_nested h w i
  refine ⟨ν,hν,fun _ => ?_⟩
  rw [he]
  exact Submodule.subset_span ⟨w,i,rfl⟩

def degreeSum (b : P.Base) : List b.support → b.support → M
  | [],i => P.root i
  | j :: w,i => P.root j + degreeSum b w i

theorem positive_nested (w : List b.support) (i : b.support) :
    Homogeneous (degreeSum b w i) (nested (E K) w i) := by
  induction w with
  | nil => exact E_degree _
  | cons j _ hw => exact (E_degree j).lie hw

theorem negative_nested (w : List b.support) (i : b.support) :
    Homogeneous (-degreeSum b w i) (nested (F K) w i) := by
  induction w with
  | nil => exact F_degree _
  | cons j w hw =>
    rw [degreeSum,neg_add]
    exact (F_degree j).lie hw

end GI.Geck.Bruhat
