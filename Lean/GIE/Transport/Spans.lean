module

public import GIE.Transport.CommonPrime

@[expose] public section

/-!
# Testing Gram recovery after compression

Two families of columns spanning the same subspace give the same answer
to the recovery test. On an independent family it suffices to test the
small square Gram matrix for a trivial kernel.
-/

namespace GIE.Transport

open Matrix

variable {K m n k l : Type*} [Field K] [Fintype m] [Fintype n] [Fintype k] [Fintype l]

def SameColumns (A : Matrix m n K) (C : Matrix m k K) : Prop :=
  (∃ D : Matrix k n K, C * D = A) ∧ (∃ E : Matrix n k K, A * E = C)

variable {A : Matrix m n K} {C : Matrix m k K} {B : Matrix m l K}

omit [Fintype m] in
theorem SameColumns.symm (h : SameColumns A C) : SameColumns C A := ⟨h.2,h.1⟩

omit [Fintype m] in
theorem SameColumns.trans (h : SameColumns A C) (g : SameColumns C B) :
    SameColumns A B := by
  obtain ⟨⟨D,hd⟩,⟨E,he⟩⟩ := h
  obtain ⟨⟨F,hf⟩,⟨G,hg⟩⟩ := g
  exact ⟨⟨F*D,by rw [← Matrix.mul_assoc,hf,hd]⟩,⟨E*G,by rw [← Matrix.mul_assoc,he,hg]⟩⟩

theorem GramSafe.transfer (h : GramSafe A) (r : SameColumns A C) : GramSafe C := by
  obtain ⟨W,hw⟩ := h
  obtain ⟨⟨D,hd⟩,⟨E,he⟩⟩ := r
  refine ⟨W * Dᵀ,?_⟩
  calc
    _ = W * ((C * D)ᵀ * C) := by
      rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = W * (Aᵀ * (A * E)) := by rw [hd,he]
    _ = C := by rw [← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc W,hw,he]

theorem SameColumns.safe (h : SameColumns A C) : GramSafe A ↔ GramSafe C :=
  ⟨fun a => a.transfer h, fun c => c.transfer h.symm⟩

theorem GramSafe.of_gram [DecidableEq k] (h : IsUnit (Cᵀ * C)) : GramSafe C := by
  obtain ⟨u,hu⟩ := h
  refine ⟨C * (↑u⁻¹ : Matrix k k K),?_⟩
  rw [Matrix.mul_assoc,← hu,Units.inv_mul,Matrix.mul_one]

theorem safe_of_basis [DecidableEq k] (h : LinearIndependent K C.col) :
    GramSafe C ↔ IsUnit (Cᵀ * C) := by
  refine ⟨?_, GramSafe.of_gram⟩
  rintro ⟨W,hw⟩
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  apply (Matrix.mulVec_injective_iff.mpr h)
  rw [← hw]
  simpa only [Matrix.mulVec_mulVec] using congrArg W.mulVec e

omit [Fintype m] in
theorem same_of_span (h : ∀ j, A.col j ∈ Submodule.span K (Set.range C.col))
    (g : ∀ j, C.col j ∈ Submodule.span K (Set.range A.col)) :
    SameColumns A C := by
  rw [← Matrix.range_mulVecLin] at h g
  choose D hD using h
  choose E hE using g
  exact ⟨⟨Matrix.of (fun i j => D j i),by ext i j; exact congrFun (hD j) i⟩,
    ⟨Matrix.of (fun i j => E j i),by ext i j; exact congrFun (hE j) i⟩⟩

/-- Every family with the same Gram matrix satisfies the same linear
identities among its columns, provided it passes the recovery test. -/
theorem GramSafe.translate {r : Type*} [Fintype r] {Y : Matrix r n K}
    (h : GramSafe Y) (e : Yᵀ * Y = Aᵀ * A)
    (P : Matrix n k K) (D : Matrix k n K) (eq : A * P * D = A) :
    Y * P * D = Y := by
  obtain ⟨W,hw⟩ := h
  rw [← hw,e]
  calc
    _ = W * (Aᵀ * (A * P * D)) := by simp only [Matrix.mul_assoc]
    _ = W * (Aᵀ * A) := by rw [eq]

end GIE.Transport
