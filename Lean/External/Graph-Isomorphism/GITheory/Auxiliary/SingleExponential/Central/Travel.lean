module

public import GITheory.Auxiliary.SingleExponential.Central.Prescription

@[expose] public section

/-!
# Transporting prescribed blocks to a common origin

Allowed maps compose. The coordinate identification on the free
factor makes the prescribed transport invertible. Its inverse is
again allowed, by absorbing the return scalar in the free matrix.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

namespace Prescription

variable (P : Prescription F G I)
variable {i j k : I} {g h : G}
    (a : P.ρ.act i g = j) (b : P.ρ.act j h = k)

theorem apply (A : P.Free i j) (x : P.Block i) :
    P.tensor a A x = (P.σ a ∘ x) ᵥ* (A ⊗ₖ P.δ a) := rfl

theorem compose (A : P.Free i j) (B : P.Free j k) :
    ∃ c : (P.K k)ˣ, ∀ x,
      P.tensor b B (P.tensor a A x) =
        P.tensor (chain a b) (c.val • ((A.map (P.σ b)) * B)) x := by
  obtain ⟨c,hc⟩ := P.δ_mul a b
  refine ⟨c,fun x => ?_⟩
  have he : P.σ b ∘ ((P.σ a ∘ x) ᵥ* (A ⊗ₖ P.δ a)) =
      (P.σ (chain a b) ∘ x) ᵥ* ((A.map (P.σ b)) ⊗ₖ ((P.δ a).map (P.σ b))) := by
    have hf : P.σ b ∘ (P.σ a ∘ x) = P.σ (chain a b) ∘ x :=
      funext fun _ => P.σ_mul a b _
    have hm : (A ⊗ₖ P.δ a).map (P.σ b) =
        (A.map (P.σ b)) ⊗ₖ ((P.δ a).map (P.σ b)) := by
      ext ⟨u,v⟩ ⟨r,s⟩
      simp
    rw [← hf,← hm]
    exact funext (RingHom.map_vecMul (P.σ b).toRingEquiv.toRingHom _ _)
  rw [apply,apply,apply,he,vecMul_vecMul,← mul_kronecker_mul,hc,kronecker_smul,smul_kronecker]

theorem join {A : P.Block i →ₗ[F] P.Block j} {B : P.Block j →ₗ[F] P.Block k}
    (ha : P.Fits a A) (hb : P.Fits b B) : P.Fits (chain a b) (B.comp A) := by
  obtain ⟨U,rfl⟩ := ha
  obtain ⟨V,rfl⟩ := hb
  obtain ⟨c,hc⟩ := P.compose a b U V
  exact ⟨_,LinearMap.ext hc⟩

def standard (i j : I) : P.Free i j :=
  Matrix.of fun u v => if u.val = v.val then 1 else 0

theorem back (a : P.ρ.act i g = j) : P.ρ.act j g⁻¹ = i := (P.ρ.act_eq_iff i j g).mp a

theorem round :
    (P.standard i j).map (P.σ (P.back a)) * P.standard j i = 1 := by
  ext x y
  let z := Fin.cast (P.p_eq a) x
  rw [Matrix.mul_apply,Finset.sum_eq_single z]
  · simp [standard,z,Matrix.one_apply,Fin.ext_iff]
  · intro r _ hr
    have he : x.val ≠ r.val := fun e => hr (Fin.ext e.symm)
    simp [standard,he]
  · simp

theorem scaled (A : P.Free i j) (c : P.K j) (x : P.Block i) :
    P.tensor a (c • A) x = c • P.tensor a A x := by
  rw [apply,apply,smul_kronecker,vecMul_smul]

theorem identity (i : I) (x : P.Block i) : P.tensor (P.ρ.act_one i) 1 x = x := by
  rw [apply,P.δ_one,one_kronecker_one,vecMul_one]
  exact funext fun _ => P.σ_one _ _

def basic := P.tensor a (P.standard i j)

theorem returns : ∃ c : (P.K i)ˣ, ∀ x, P.basic (P.back a) (P.basic a x) = c.val • x := by
  obtain ⟨c,hc⟩ := P.compose a (P.back a) (P.standard i j) (P.standard j i)
  refine ⟨c,fun x => ?_⟩
  rw [basic,basic,hc,P.round a,scaled]
  have one (l : G) (hl : P.ρ.act i l = i) (he : l = 1) : P.tensor hl 1 x = x := by
    subst l
    exact P.identity i x
  rw [one _ _ (mul_inv_cancel g)]

theorem bijective : Function.Bijective (P.basic a) := by
  obtain ⟨c,hc⟩ := P.returns a
  constructor
  · intro x y h
    have he := congrArg (P.basic (P.back a)) h
    rw [hc,hc] at he
    exact (smul_right_injective _ c.ne_zero) he
  intro y
  obtain ⟨d,hd⟩ := P.returns (P.back a)
  refine ⟨P.basic (P.back a) ((d⁻¹).val • y),?_⟩
  have hb : P.basic (P.back (P.back a)) = P.basic a := by
    simp only [inv_inv]
  rw [← hb,hd,smul_smul,Units.mul_inv,one_smul]

def travel : P.Block i ≃ₗ[F] P.Block j := LinearEquiv.ofBijective _ (P.bijective a)

theorem forward : P.Fits a (P.travel a).toLinearMap := ⟨P.standard i j,rfl⟩

theorem backward : P.Fits (P.back a) (P.travel a).symm.toLinearMap := by
  obtain ⟨c,hc⟩ := P.returns a
  refine ⟨(c⁻¹).val • P.standard j i,LinearMap.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := (P.travel a).surjective y
  rw [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,scaled]
  change x = (c⁻¹).val • P.basic (P.back a) (P.basic a x)
  rw [hc,smul_smul,Units.inv_mul,one_smul]

end Prescription
end GI.Auxiliary.SingleExponential.Central
