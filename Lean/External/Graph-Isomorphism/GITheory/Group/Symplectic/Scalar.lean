module

public import GITheory.Group.Symplectic.Plane

@[expose] public section

/-!
# Restricting the scalars of SL₂

The determinant identity embeds SL₂ over the extension into the
symplectic isometry group over the base. Its orbit on any nonzero
column contains all nonzero columns.
-/

namespace GI.Symplectic

open Matrix
open scoped MatrixGroups

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

def column (g : SL(2,E)) (x : E × E) : E × E :=
  (g.val 0 0 * x.1 + g.val 0 1 * x.2, g.val 1 0 * x.1 + g.val 1 1 * x.2)

theorem column_mul (g h : SL(2,E)) (x : E × E) :
    column (g*h) x = column g (column h x) := by
  simp only [column,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  ext <;> ring

theorem column_one (x : E × E) : column 1 x = x := by
  simp [column]

def restrict (g : SL(2,E)) : (E × E) ≃ₗ[F] (E × E) where
  toFun := column g
  map_add' x y := by
    simp only [column,Prod.fst_add,Prod.snd_add]
    ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' c x := by
    ext <;> simp [column,smul_add]
  invFun := column g⁻¹
  left_inv x := by rw [← column_mul,inv_mul_cancel,column_one]
  right_inv x := by rw [← column_mul,mul_inv_cancel,column_one]

variable (ℓ : E →ₗ[F] F)

theorem column_pair (g : SL(2,E)) (x y : E × E) :
    pair ℓ (column g x) (column g y) = pair ℓ x y := by
  apply congrArg ℓ
  have hg := g.property
  rw [det_fin_two] at hg
  calc
    _ = (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) *
        (x.2 * y.1 - x.1 * y.2) := by simp only [column]; ring
    _ = _ := by rw [hg,one_mul]

def includeSL : SL(2,E) →* Sp ℓ :=
  MonoidHom.mk' (fun g => ⟨restrict g, column_pair ℓ g⟩)
    (fun g h => ext (column_mul g h))

theorem includeSL_apply (g : SL(2,E)) (x : E × E) :
    (includeSL ℓ g).val x = column g x := rfl

theorem injective : Function.Injective (includeSL ℓ) := by
  intro g h he
  have h₁ := congrArg (fun z : Sp ℓ => z.val (1,0)) he
  have h₂ := congrArg (fun z : Sp ℓ => z.val (0,1)) he
  simp [includeSL_apply,column] at h₁ h₂
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₁.1
  · exact h₂.1
  · exact h₁.2
  · exact h₂.2

theorem transitive (x : E × E) (hx : x ≠ 0) :
    ∃ g : SL(2,E), (includeSL ℓ g).val (1,0) = x := by
  obtain ⟨a,b⟩ := x
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := fun he => hx (by rw [he]; rfl)
    let g : SL(2,E) := ⟨!![0,-b⁻¹;b,0], by simp [det_fin_two,hb]⟩
    refine ⟨g,?_⟩
    rw [includeSL_apply]
    simp [g,column]
  · let g : SL(2,E) := ⟨!![a,0;b,a⁻¹], by simp [det_fin_two,ha]⟩
    refine ⟨g,?_⟩
    rw [includeSL_apply]
    simp [g,column]

end GI.Symplectic
