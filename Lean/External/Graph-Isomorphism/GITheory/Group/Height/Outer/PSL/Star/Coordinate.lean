module

public import GITheory.Group.Height.Outer.PSL.Star.Pencil
public import GITheory.Group.Height.Outer.PSL.Field.Root

@[expose] public section

/-!
# Lift each root image to a transvection

The intrinsic projective recognition theorem uses a third coordinate.
Each conjugator transports a coordinate vector and the corresponding
coordinate functional in opposite directions.
-/

namespace GI.Height.OuterBudget.Star

open Matrix GI.LinearRoot Projective
open scoped MatrixGroups

variable {F : Type*} [Field F] {n : ℕ} {i j : Fin (n+3)}

def coordinateRay (hij : i ≠ j) (a : Fˣ) : Ray F (Fin (n+3) → F) where
  v := Pi.single i (a : F)
  f := LinearMap.proj j
  v_ne := Pi.single_ne_zero_iff.mpr a.ne_zero
  f_ne h := by
    have hv := LinearMap.congr_fun h (Pi.single j (1 : F))
    simp at hv
  kill := by simp [hij.symm]

theorem coordinateRay_rep (hij : i ≠ j) (a : Fˣ) : (coordinateRay hij a).Rep (root hij (a : F)) := by
  refine ⟨_,rfl,fun t => ?_⟩
  funext k
  rw [root_apply]
  by_cases he : k = i
  · subst k
    simp [coordinateRay,mul_comm]
  simp [coordinateRay,he]

theorem third (hij : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_contra! h
  have ht : (Finset.univ : Finset (Fin (n+3))) ⊆ {i,j} := by
    intro k _
    by_cases hi : i = k
    · simp [hi]
    simp [h k hi]
  have hc := Finset.card_le_card ht
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_pair hij] at hc
  omega

theorem image [Finite F] (e : MulAut PSL(n+3,F)) (hij : i ≠ j) (a : Fˣ) :
    ∃ r : Ray F (Fin (n+3) → F), r.Rep (e (root hij (a : F))) := by
  obtain ⟨k,hik,hjk⟩ := third hij
  obtain ⟨t,b,ht⟩ := preserve hij hik hjk (a : F) e
  change t * e (root hij (a : F)) * t⁻¹ = root hij b at ht
  have hb : b ≠ 0 := by
    intro he
    rw [he,root_zero] at ht
    have hx : (MulAut.conj t * e) (root hij (a : F)) = 1 := ht
    rw [← map_one (MulAut.conj t * e)] at hx
    have hn := (MulAut.conj t * e).injective hx
    exact a.ne_zero (root_injective hij (hn.trans (root_zero _).symm))
  obtain ⟨r,hr⟩ := (coordinateRay_rep hij (Units.mk0 b hb)).conjugate t⁻¹
  refine ⟨r,?_⟩
  change r.Rep (t⁻¹ * root hij b * (t⁻¹)⁻¹) at hr
  rwa [← ht,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] at hr

end GI.Height.OuterBudget.Star
