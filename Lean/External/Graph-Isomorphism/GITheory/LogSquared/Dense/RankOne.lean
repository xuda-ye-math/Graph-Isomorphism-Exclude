module

public import GITheory.LogSquared.Dense.Two

@[expose] public section

/-!
# Turning a rectangular family into directions in the natural action
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}
open Matrix
open scoped MatrixGroups
variable {c d : ℕ}

namespace Block
variable {A : Block F n a} {B : Block F n b} {C : Block F n c}
    (H : Subgroup SL(n,F))

def form (B : Block F n b) (w : Vec F b) : Vec F n →ₗ[F] F where
  toFun v := w ⬝ᵥ (B.get *ᵥ v)
  map_add' := by intro _ _; rw [mulVec_add,dotProduct_add]
  map_smul' := by intro _ _; rw [mulVec_smul,dotProduct_smul]; rfl

theorem form_ne (B : Block F n b) (w : Vec F b) (hw : w ≠ 0) : form B w ≠ 0 := by
  intro he
  apply hw
  funext i
  have ht : w ⬝ᵥ (B.get *ᵥ (B.put *ᵥ Pi.single i 1)) = 0 :=
    DFunLike.congr_fun he (B.put *ᵥ Pi.single i 1)
  rwa [mulVec_mulVec,B.split,one_mulVec,dotProduct_single,mul_one] at ht

theorem rank_action (h : B.get * A.put = 0) (u : Vec F a) (w : Vec F b) (s : F) (v : Vec F n) :
    (shear h (vecMulVec u (s • w))).val *ᵥ v =
      v + (s * form B w v) • (A.put *ᵥ u) := by
  rw [shear_val,add_mulVec,one_mulVec,entry,← mulVec_mulVec,← mulVec_mulVec,
    vecMulVec_mulVec,smul_dotProduct,smul_eq_mul,← mulVec_smul]
  congr 2
  funext i
  exact mul_comm _ _

theorem direction {h : B.get * A.put = 0} (w : Vec F b) (u : Vec F a)
    (hu : ∀ s : F, vecMulVec u (s • w) ∈ allowed H h) :
    A.put *ᵥ u ∈ directions (natural H) (form B w) := by
  refine ⟨?_,fun s => ⟨⟨shear h (vecMulVec u (s • w)),hu s⟩,rank_action h u w s⟩⟩
  change w ⬝ᵥ (B.get *ᵥ (A.put *ᵥ u)) = 0
  rw [mulVec_mulVec,h,zero_mulVec,dotProduct_zero]

theorem many [Finite F] {h : B.get * A.put = 0} (w : Vec F b) (U : AddSubgroup (Vec F a))
    (hu : ∀ u ∈ U, ∀ s : F, vecMulVec u (s • w) ∈ allowed H h) :
    Nat.card U ≤ Nat.card F ^ finrank F (directions (natural H) (form B w)) := by
  rw [← linear_size]
  refine Nat.card_le_card_of_injective
    (fun u : U => (⟨_,direction H w u.val (hu _ u.property)⟩ :
      directions (natural H) (form B w))) ?_
  intro x y he
  have hx : A.get *ᵥ (A.put *ᵥ x.val) = A.get *ᵥ (A.put *ᵥ y.val) :=
    congrArg (fun z => A.get *ᵥ z.val) he
  rw [mulVec_mulVec,mulVec_mulVec,A.split,one_mulVec,one_mulVec] at hx
  exact Subtype.ext hx

end Block
end GI.LogSquared.Dense
