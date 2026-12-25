module

public import GITheory.Group.Symplectic.Scalar
public import GITheory.Group.Semisimple.Conjugate

@[expose] public section

/-!
# One symplectic transvection and its conjugates

Conjugating a rank-one transvection amounts to transporting its
direction. Hence the embedded extension-field group reaches every
conjugate, including in characteristic two.
-/

namespace GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable (ℓ : E →ₗ[F] F)

def shear (v : E × E) : (E × E) ≃ₗ[F] (E × E) where
  toFun x := x + pair ℓ v x • v
  map_add' x y := by rw [pair_add,add_smul]; abel
  map_smul' c x := by rw [pair_smul,mul_smul,RingHom.id_apply,smul_add]
  invFun x := x - pair ℓ v x • v
  left_inv x := by simp [pair_add,pair_smul]
  right_inv x := by
    have h : pair ℓ v (x - pair ℓ v x • v) = pair ℓ v x := by
      rw [sub_eq_add_neg,← neg_smul,pair_add,pair_smul,pair_self,mul_zero,add_zero]
    simp only [h,sub_add_cancel]

def transvection (v : E × E) : Sp ℓ :=
  ⟨shear ℓ v,by
    intro x y
    change pair ℓ (x + pair ℓ v x • v) (y + pair ℓ v y • v) = _
    rw [add_pair,pair_add,pair_smul,smul_pair,pair_add,pair_smul,pair_self,pair_skew ℓ x v]
    ring⟩

theorem transvection_apply (v x : E × E) :
    (transvection ℓ v).val x = x + pair ℓ v x • v := rfl

variable {ℓ}

theorem conjugate (g : Sp ℓ) (v : E × E) :
    g * transvection ℓ v * g⁻¹ = transvection ℓ (g.val v) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply ext
  intro x
  rw [mul_apply,mul_apply,transvection_apply,transvection_apply,map_add,map_smul,preserve]

theorem reaches :
    Simple.ClassTransitive (includeSL ℓ) (transvection ℓ (1,0)) := by
  intro g
  have hz : g.val (1,0) ≠ 0 := by simp
  obtain ⟨a,ha⟩ := transitive ℓ _ hz
  exact ⟨a,by rw [conjugate,conjugate,ha]⟩

theorem noncentral (hl : ℓ 1 = 1) :
    transvection ℓ (1,0) ∉ Subgroup.center (Sp ℓ) := by
  intro hc
  obtain ⟨a,ha⟩ := transitive ℓ (0,1) (by simp)
  have he := conjugate (includeSL ℓ a) (1,0)
  rw [ha,Subgroup.mem_center_iff.mp hc,mul_inv_cancel_right] at he
  have ht := congrArg (fun z : Sp ℓ => (z.val (1,0)).2) he
  simp [transvection_apply,pair,hl] at ht

end GI.Symplectic
