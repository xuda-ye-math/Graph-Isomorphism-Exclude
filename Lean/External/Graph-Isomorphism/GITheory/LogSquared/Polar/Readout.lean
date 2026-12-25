module

public import GITheory.LogSquared.Polar.Pieces

@[expose] public section

/-!
# Reading the middle and lower factors on the first half-space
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

theorem read_put (x : Vec F k) : D.get *ᵥ (D.put *ᵥ x) = x := by
  rw [mulVec_mulVec,D.split,one_mulVec]

theorem plus_inj : Function.Injective (C.plus D) := by
  intro x y h
  apply fold_inj C.twist C.sign
  apply Matrix.mulVec_injective
  funext v
  have he := congrArg (fun g => D.get *ᵥ (C.rep g (0,(C.other D).put *ᵥ v,0)).1) h
  simpa only [plus_apply,read_put,zero_add] using he

def product (a : Triangle F k) (g : SL(k,F)) (b : Triangle F k) :=
  C.minus D a * (C.base D g * C.plus D b)

theorem evaluate (a : Triangle F k) (g : SL(k,F)) (b : Triangle F k) (v : Vec F k) :
    C.rep (C.product D a g b) (D.put *ᵥ v,0,0) =
      (D.put *ᵥ (g.val *ᵥ v),
        (C.other D).put *ᵥ (fold C.twist C.sign (strict a) *ᵥ (g.val *ᵥ v)),0) := by
  simp only [product,map_mul,mul_apply_eq_comp,plus_apply,base_apply,minus_apply,
    mulVec_zero,add_zero,zero_add]
  rw [mulVec_mulVec,apply_put,← mulVec_mulVec,read_put]

theorem unique {a b c d : Triangle F k} {g h : SL(k,F)}
    (he : C.product D a g b = C.product D c h d) : a = c ∧ g = h ∧ b = d := by
  have h₁ : g = h := by
    apply Subtype.ext
    apply Matrix.mulVec_injective
    funext v
    have hx := congrArg (fun u => D.get *ᵥ (C.rep u (D.put *ᵥ v,0,0)).1) he
    simpa only [evaluate,read_put] using hx
  subst h
  have h₂ : a = c := by
    apply fold_inj C.twist C.sign
    apply Matrix.mulVec_injective
    funext v
    have hx := congrArg (fun u => (C.other D).get *ᵥ
      (C.rep u (D.put *ᵥ (g⁻¹.val *ᵥ v),0,0)).2.1) he
    have hc : g.val *ᵥ (g⁻¹.val *ᵥ v) = v := by
      rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
        SpecialLinearGroup.coe_one,one_mulVec]
    simpa only [evaluate,read_put,hc] using hx
  subst c
  exact ⟨rfl,rfl,C.plus_inj D (mul_left_cancel (mul_left_cancel he))⟩

end Chart
end GI.LogSquared.Polar
