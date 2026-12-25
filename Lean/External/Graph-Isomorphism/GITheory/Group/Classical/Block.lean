module

public import GITheory.Group.Classical.Levi

@[expose] public section

/-!
# A natural block and its contragredient

The second block may be twisted by a field automorphism. An arbitrary
additional summand is fixed pointwise. Every elementary transvection
acts as a perturbation of rank at most two.
-/

namespace GI.ClassicalGroup

open Matrix
variable {F ι Z : Type*} [Field F] [Fintype ι] [DecidableEq ι]

abbrev Space (ι F Z : Type*) := (ι → F) × (ι → F) × Z

variable (σ : F ≃+* F)

def contra : SpecialLinearGroup ι F →* Matrix ι ι F where
  toFun g := (g⁻¹.val)ᵀ.map σ
  map_one' := by rw [inv_one,SpecialLinearGroup.coe_one,transpose_one,Matrix.map_one σ
    (map_zero σ) (map_one σ)]
  map_mul' g h := by
    rw [_root_.mul_inv_rev,SpecialLinearGroup.coe_mul,transpose_mul,Matrix.map_mul]

def applyBlock (g : SpecialLinearGroup ι F) (x : Space ι F Z) : Space ι F Z :=
  (g.val *ᵥ x.1, contra σ g *ᵥ x.2.1, x.2.2)

theorem applyBlock_mul (g h : SpecialLinearGroup ι F) (x : Space ι F Z) :
    applyBlock σ (g*h) x = applyBlock σ g (applyBlock σ h x) := by
  simp only [applyBlock,SpecialLinearGroup.coe_mul,map_mul,mulVec_mulVec]

theorem applyBlock_one (x : Space ι F Z) : applyBlock σ 1 x = x := by
  simp [applyBlock]

variable [AddCommGroup Z] [Module F Z]

def linearBlock (g : SpecialLinearGroup ι F) : Space ι F Z ≃ₗ[F] Space ι F Z where
  toFun := applyBlock σ g
  map_add' x y := by simp [applyBlock,mulVec_add,Prod.mk_add_mk]
  map_smul' c x := by simp [applyBlock,mulVec_smul,Prod.smul_mk]
  invFun := applyBlock σ g⁻¹
  left_inv x := by rw [← applyBlock_mul,inv_mul_cancel,applyBlock_one]
  right_inv x := by rw [← applyBlock_mul,mul_inv_cancel,applyBlock_one]

def block (Z : Type*) [AddCommGroup Z] [Module F Z] :
    SpecialLinearGroup ι F →* (Space ι F Z ≃ₗ[F] Space ι F Z) :=
  MonoidHom.mk' (linearBlock σ) (fun g h => LinearEquiv.ext (applyBlock_mul σ g h))

theorem block_apply (g : SpecialLinearGroup ι F) (x : Space ι F Z) :
    block σ Z g x = (g.val *ᵥ x.1, contra σ g *ᵥ x.2.1, x.2.2) := rfl

theorem block_injective : Function.Injective (block (ι := ι) σ Z) := by
  intro g h he
  apply Subtype.ext
  apply Matrix.mulVec_injective
  funext x
  exact congrArg (fun e : Space ι F Z ≃ₗ[F] Space ι F Z => (e (x,0,0)).1) he

theorem contra_root {i j : ι} (h : i ≠ j) :
    contra σ (SpecialLinearGroup.transvection h (1 : F)) =
      (SpecialLinearGroup.transvection h.symm (-1 : F)).val := by
  change ((SpecialLinearGroup.transvection h (1 : F))⁻¹.val)ᵀ.map σ = _
  rw [SpecialLinearGroup.transvection_inv,SpecialLinearGroup.transvection_coe,
    SpecialLinearGroup.transvection_coe,transpose_add,transpose_one,transpose_single,
    Matrix.map_add,Matrix.map_one σ (map_zero σ) (map_one σ),Matrix.map_single,
    map_neg,map_one]
  exact map_add σ

theorem block_root {i j : ι} (h : i ≠ j) (x : Space ι F Z) :
    block σ Z (SpecialLinearGroup.transvection h (1 : F)) x =
      x + (x.1 j • (Pi.single i 1,0,0) + x.2.1 i • (0,Pi.single j (-1),0)) := by
  rw [block_apply,contra_root]
  ext k
  · change (SpecialLinearGroup.transvection h (1 : F) • x.1) k = _
    rw [LinearRoot.root_apply]
    by_cases he : k = i <;> simp [he]
  · change (SpecialLinearGroup.transvection h.symm (-1 : F) • x.2.1) k = _
    rw [LinearRoot.root_apply]
    by_cases he : k = j <;> simp [he]
  · simp

theorem block_rank {i j : ι} (h : i ≠ j) :
    Simple.LowRank (block σ Z) (SpecialLinearGroup.transvection h (1 : F)) 2 := by
  let l : Module.Dual F (Space ι F Z) :=
    (LinearMap.proj j).comp (LinearMap.fst _ _ _)
  let m : Module.Dual F (Space ι F Z) :=
    (LinearMap.proj i).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  exact Simple.LowRank.two _ _ l m (block_root σ h)

end GI.ClassicalGroup
