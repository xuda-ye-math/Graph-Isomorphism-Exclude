module

public import GIE.Scalars.Indices
public import Isomorphism.LogSquared.QuotientRAM.SylowAction

@[expose] public section

/-! # The scalar period on a primary quotient of a permutation subgroup -/

noncomputable section
namespace GIE.Scalars

open GI GI.FiniteAlgebra Equiv
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable {p b : ℕ} [Fact p.Prime]

variable {Q E : Type} [Group Q] [IsMulCommutative Q] [Field E]

def restrict (u : MulAut G) (P : Subgroup G) (s : ∀ x, x ∈ P ↔ u x ∈ P) :
    MulAut P where
  toFun x := ⟨_,(s _).mp x.property⟩
  invFun x := ⟨u.symm x.val,(s _).mpr (by simp)⟩
  left_inv x := Subtype.ext (u.symm_apply_apply _)
  right_inv x := Subtype.ext (u.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

theorem scalar [Finite G] (ρ : G →* Perm (Fin b)) (faithful : Function.Injective ρ)
    (q : G →* Q) (onto : Function.Surjective q) (primary : IsPGroup p Q)
    (u : MulAut G) (s : Perm (Fin b)) (norm : ∀ g, ρ (u g) = s⁻¹ * ρ g * s)
    (f : Q → E) (c : E) (add : ∀ x y, f (x*y) = f x + f y)
    (eqn : ∀ x, f (q (u x)) = c*f (q x)) (nz : ∃ x, f x ≠ 0) :
    ∃ j : ℕ, 0 < j ∧ j ≤ b*b ∧ c^j = 1 := by
  obtain ⟨P,h,a,hp,he⟩ := GI.LogSquared.QuotientChief.sylow_lift q onto primary u
  let S := (P : Subgroup G)
  let v := u * MulAut.conj a⁻¹
  have hv (x : G) : v x = u (a⁻¹*x*a) := by simp [v]
  have k (x : G) : x ∈ S ↔ v x ∈ S := by rw [hv]; exact hp _
  let z := restrict v S k
  have zv (x : S) : (z x).val = u (a⁻¹*x.val*a) := hv x.val
  apply pair_period (ρ.comp S.subtype) p z (ρ a * s) _
    (faithful.comp S.subtype_injective) (fun x => f (q x.val)) c _ _ P.isPGroup
  · obtain ⟨x,hx⟩ := nz
    obtain ⟨y,hy,rfl⟩ := (show x ∈ S.map q from h.symm ▸ Subgroup.mem_top x)
    exact ⟨⟨y,hy⟩,hx⟩
  · intro x
    change ρ (z x).val = (ρ a*s)⁻¹ * ρ x.val * (ρ a*s)
    rw [zv,norm,map_mul,map_mul,map_inv,mul_inv_rev]
    simp only [mul_assoc]
  · intro x y
    rw [Subgroup.coe_mul,map_mul,add]
  · intro x
    rw [zv,he,eqn]

end GIE.Scalars
