module

public import GITheory.LogSquared.Dense.Brackets

@[expose] public section

/-!
# Index bounds for the two orientations of a rectangle

Two inputs with the same left coset differ by an allowed shear. The
bound applies to every additive parametrization of a single block.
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

def cols : (Fin b → Vec F a) →+ Rect F a b :=
  (Matrix.ofAddEquiv.trans (transposeAddEquiv _ _ _)).toAddMonoidHom

def rows : (Fin a → Vec F b) →+ Rect F a b := Matrix.ofAddEquiv.toAddMonoidHom

theorem loss [Finite F] (h : B.get * A.put = 0) (p : (Fin d → Vec F c) →+ Rect F a b) :
    Nat.card F^(c*d) ≤ Nat.card ((allowed H h).comap p) * H.index := by
  let φ : (⊤ : AddSubgroup (Fin d → Vec F c)) → SL(n,F) ⧸ H :=
    fun x => QuotientGroup.mk (shear h (p x.val))
  have hf : ∀ u v, φ u = φ v → u.val - v.val ∈ (allowed H h).comap p := by
    intro u v he
    have hm : (shear h (p v.val))⁻¹ * shear h (p u.val) ∈ H := QuotientGroup.eq.mp he.symm
    have hx : shear h (p (u.val - v.val)) = (shear h (p v.val))⁻¹ * shear h (p u.val) := by
      rw [eq_inv_mul_iff_mul_eq,← shear_add,← map_add,add_sub_cancel]
    change shear h (p (u.val - v.val)) ∈ H
    rwa [hx]
  have hb := fiber_bound _ _ φ hf
  rw [AddSubgroup.card_top,Nat.card_fun,Nat.card_fin,← Subgroup.index_eq_card] at hb
  unfold Vec at hb
  rwa [Nat.card_fun,Nat.card_fin,← pow_mul] at hb

theorem rectangle (U : AddSubgroup (Fin b → Vec F a)) (W : AddSubgroup (Fin b → Vec F c))
    (i : Fin b) {u : Vec F a} {w : Vec F c} (hu : u ∈ column U i) (hw : w ∈ row W i) :
    ∃ X ∈ U, ∃ Y ∈ W, cols X * rows Y = vecMulVec u w := by
  obtain ⟨X,hx,rfl⟩ := (projected _ _ _).mp hu
  obtain ⟨Y,hy,rfl⟩ := (projected _ _ _).mp hw
  refine ⟨X,hx.1,Y,hy.1,?_⟩
  ext l j
  change ((Matrix.of X)ᵀ * Matrix.of Y) l j = X i l * Y i j
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · rfl
  · intro m _ hm
    change X m l * Y m j = 0
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · rw [hy.2 m hlt,Pi.zero_apply,mul_zero]
    rw [hx.2 m hgt,Pi.zero_apply,zero_mul]
  simp

end Block
end GI.LogSquared.Dense
