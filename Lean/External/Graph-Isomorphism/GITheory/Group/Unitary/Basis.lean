module

public import GITheory.Group.Unitary.Field

@[expose] public section

/-!
# Explicit hyperbolic coordinates for a diagonal Hermitian form

A scalar of norm minus one and a scalar of trace one turn each
orthonormal pair into a hyperbolic pair. This works without division
by two, including over fields of characteristic two.
-/

namespace GI.Hermitian

open ClassicalGroup
variable {F ι κ I : Type*} [Field F] [StarRing F] {α β : F}

theorem plane (ha : star α * α = -1) (hb : β + star β = 1) (x y u v : F) :
    star (x - β*y + y) * (u - β*v + v) +
      star (α * (x - β*y)) * (α * (u - β*v)) = star x * v + star y * u := by
  rw [star_mul α,mul_assoc _ (star α),← mul_assoc (star α),ha]
  simp only [star_add,star_sub,star_mul]
  linear_combination -star y * v * hb

def mix (α β : F) :
    Space ι F (κ → F) →ₗ[F] Space ι F (κ → F) where
  toFun x := (fun i => x.1 i - β * x.2.1 i + x.2.1 i,
    fun i => α * (x.1 i - β * x.2.1 i),x.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

theorem mix_injective (ha : star α * α = -1) (β : F) :
    Function.Injective (mix (ι := ι) (κ := κ) α β) := by
  have hne : α ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at ha
    exact neg_ne_zero.mpr one_ne_zero ha.symm
  intro x y he
  have hl (i : ι) : x.1 i - β * x.2.1 i + x.2.1 i =
      y.1 i - β * y.2.1 i + y.2.1 i := congrArg (fun z => z.1 i) he
  have hr (i : ι) : x.1 i - β * x.2.1 i = y.1 i - β * y.2.1 i :=
    mul_left_cancel₀ hne (congrArg (fun z => z.2.1 i) he)
  have h₂ (i : ι) : x.2.1 i = y.2.1 i := add_left_cancel ((hl i).trans
    (by rw [hr]))
  exact Prod.ext (funext fun i => sub_left_inj.mp (by simpa only [h₂ i] using hr i))
    (Prod.ext (funext h₂) (congrArg (fun z => z.2.2) he))

variable [Finite F] [Fintype ι] [Fintype κ] [Fintype I]

noncomputable def unpack (ι κ F : Type*) [Field F] :
    Space ι F (κ → F) ≃ₗ[F] ((ι ⊕ ι ⊕ κ) → F) :=
  ((LinearEquiv.refl F (ι → F)).prodCongr
    (LinearEquiv.sumArrowLequivProdArrow ι κ F F).symm).trans
      (LinearEquiv.sumArrowLequivProdArrow ι (ι ⊕ κ) F F).symm

noncomputable def coordinates (ha : star α * α = -1) (β : F)
    (e : I ≃ ι ⊕ ι ⊕ κ) : Space ι F (κ → F) ≃ₗ[F] (I → F) :=
  let hi := mix_injective (ι := ι) (κ := κ) ha β
  let a := LinearEquiv.ofBijective _ ⟨hi,Finite.surjective_of_injective hi⟩
  (a.trans (unpack ι κ F)).trans (LinearEquiv.funCongrLeft F F e)

theorem standard (ha : star α * α = -1) (hb : β + star β = 1)
    (e : I ≃ ι ⊕ ι ⊕ κ) (x y : Space ι F (κ → F)) :
    pairing starRingAut (coordinates ha β e x) (coordinates ha β e y) =
      hermitian starRingAut (pairing starRingAut) x y := by
  let t (w : Space ι F (κ → F)) := unpack ι κ F (mix α β w)
  change ∑ i, star (t x (e i)) * t y (e i) = _
  rw [e.sum_comp (fun i => star (t x i) * t y i),Fintype.sum_sum_type,
    Fintype.sum_sum_type,← add_assoc]
  simp only [hermitian,pairing,dotProduct,Function.comp_apply,starRingAut_apply,
    star_sum,star_mul,star_star]
  congr 1
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact plane ha hb _ _ _ _

end GI.Hermitian
