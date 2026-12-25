module

public import GITheory.LogSquared.Polar.Representation
public import GITheory.LogSquared.Models.MapClassical

@[expose] public section

/-!
# Alternating form in the symplectic catalogue

The catalogue has the opposite sign from Matrix.J. Work directly
with the displayed matrix in both directions of the isometry test.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix Module GI.Simple.ClassicalBridge GI.ClassicalGroup
open _root_.CFSG.Open
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {l m : ℕ}

open Models

theorem gram_test (M : Matrix I I F) (A : Matrix I I F) :
    Aᵀ * M * A = M ↔ ∀ x y : I → F,
      (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ y)) = x ⬝ᵥ (M *ᵥ y) := by
  have he (x y : I → F) : (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ y)) =
      x ⬝ᵥ ((Aᵀ * M * A) *ᵥ y) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec x,vecMul_transpose]
  simp only [he]
  constructor
  · intro h
    rw [h]
    exact fun _ _ => rfl
  intro h
  apply Matrix.mulVec_injective
  funext y i
  simpa only [single_dotProduct,one_mul] using h (Pi.single i 1) y

theorem gram_square : gram l F * gram l F = -1 := by
  rw [Models.gram,fromBlocks_multiply]
  simp [← fromBlocks_one,fromBlocks_neg]

theorem gram_invariant (g : StatedSp l F) :
    ∀ x y : Pair l → F, natural (StatedSp l F) g x ⬝ᵥ (gram l F *ᵥ natural (StatedSp l F) g y)
      = x ⬝ᵥ (gram l F *ᵥ y) := by
  obtain ⟨w,hw⟩ := sp_equiv l F
  obtain ⟨a,rfl⟩ := w.surjective g
  apply (gram_test (gram l F) (w a).val.val).mp
  rw [hw]
  exact (symplectic_iff _).mp a.property

theorem gram_pair : Nonempty (Pairing (natural (StatedSp l F))) := by
  let f (x : Pair l → F) : Dual F (Pair l → F) :=
    { toFun y := x ⬝ᵥ (gram l F *ᵥ y)
      map_add' y z := by rw [mulVec_add,dotProduct_add]
      map_smul' a y := by rw [mulVec_smul,dotProduct_smul]; rfl }
  refine ⟨⟨f,?_,gram_invariant⟩⟩
  intro x y h
  funext i
  have hh (v : Pair l → F) :
      x ⬝ᵥ (gram l F *ᵥ (gram l F *ᵥ v)) = y ⬝ᵥ (gram l F *ᵥ (gram l F *ᵥ v)) :=
    LinearMap.congr_fun h _
  simpa only [mulVec_mulVec,gram_square,neg_mulVec,one_mulVec,dotProduct_neg,
    dotProduct_single,mul_one,neg_inj] using hh (Pi.single i 1)

end GI.LogSquared.Polar
