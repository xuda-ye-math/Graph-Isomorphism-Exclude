module

public import GITheory.LogSquared.Polar.Readout

@[expose] public section

/-!
# A common fixed space for a product of four triangular families
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]
variable {Z : Type} [AddCommGroup Z] [Module F Z]

namespace Chart
variable (C : Chart F G Z l) (D : Block F l k)

abbrev Parameters (F : Type) (k : ℕ) :=
  Triangle F k × (Triangle F k × Triangle F k) × Triangle F k

omit [Field F] in
theorem parameters [Finite F] :
    Nat.card (Parameters F k) = Nat.card F^(4*k.choose 2) := by
  unfold Parameters
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,triangle_count,← pow_add,← pow_add,← pow_add]
  congr 1
  omega

def enumerate (a : Parameters F k) : G := C.product D a.1 (middle a.2.1) a.2.2

theorem injective [Finite F] : Function.Injective (C.enumerate D) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ he
  obtain ⟨h₁,h₂,h₃⟩ := C.unique D he
  exact Prod.ext h₁ (Prod.ext (middle_inj h₂) h₃)

theorem member [Finite F] [Finite G] {H : Subgroup G}
    (h : ∀ g, C.base D g ∈ H) (hk : 4 ≤ k) (ht : H.index < Nat.card F^(k.choose 2))
    (a : Parameters F k) : C.enumerate D a ∈ H :=
  H.mul_mem (C.minus_mem D h hk ht _) (H.mul_mem (h _) (C.plus_mem D h hk ht _))

def read : Whole F Z l →ₗ[F] Vec F k × Vec F k :=
  (D.get.mulVecLin.comp (LinearMap.fst _ _ _)).prod
    ((C.other D).get.mulVecLin.comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)))

theorem unchanged (g : SL(k,F)) {x : Vec F l} (hx : D.get *ᵥ x = 0) :
    (extend D g).val *ᵥ x = x := by
  rw [extend_val,add_mulVec,one_mulVec,← mulVec_mulVec,hx,mulVec_zero,add_zero]

theorem fixed (a : Parameters F k) (v : Whole F Z l) (hv : C.read D v = 0) :
    C.rep (C.enumerate D a) v = v := by
  obtain ⟨x,y,z⟩ := v
  have hx : D.get *ᵥ x = 0 := congrArg Prod.fst hv
  have hy : (C.other D).get *ᵥ y = 0 := congrArg Prod.snd hv
  simp only [enumerate,product,map_mul,mul_apply_eq_comp,plus_apply,base_apply,minus_apply,
    hx,hy,mulVec_zero,add_zero,unchanged _ _ hx,unchanged _ _ hy]

end Chart
end GI.LogSquared.Polar
