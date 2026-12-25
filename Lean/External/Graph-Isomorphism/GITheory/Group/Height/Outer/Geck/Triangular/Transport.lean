module

public import GITheory.Group.Height.Outer.Geck.Triangular.Final
public import GITheory.Group.Height.Outer.Geck.Positive.Orbit
public import GITheory.Group.Height.Outer.Geck.Weyl.Projection
public import GITheory.Group.Height.Outer.Geck.Exponential.Adjoint

@[expose] public section

/-!
# Transport of adjoint degrees to simple roots

The monomial subgroup lifts each Weyl element. Conjugation preserves
the adjoint algebra in characteristic zero and transports the weight
of a matrix. The sign criterion then reduces any nonzero adjoint
degree to a simple root.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι]
    {K : Type*} [Field K] {A : Mat b K} {μ : M}

theorem matrix_conj_injective (g : Rep b K) :
    Function.Injective (fun X : Mat b K => matrix g * X * matrix g⁻¹) := by
  have h (X : Mat b K) :
      matrix g⁻¹ * (matrix g * X * matrix g⁻¹) * matrix g = X := by
    rw [← mul_assoc,← mul_assoc,← matrix_mul,inv_mul_cancel,matrix_one,one_mul,
      mul_assoc,← matrix_mul,inv_mul_cancel,matrix_one,mul_one]
  exact Function.LeftInverse.injective (g := fun Y => matrix g⁻¹ * Y * matrix g) h

theorem matrix_conj_ne_zero (g : Rep b K) (hn : A ≠ 0) :
    matrix g * A * matrix g⁻¹ ≠ 0 := by
  intro he
  exact hn (matrix_conj_injective g (by simpa using he))

variable [P.IsReduced]

theorem adjoint_lift (b : P.Base) (K : Type*) [Field K] (w : P.weylGroup) :
    ∃ g ∈ group b K, Moves w g := by
  obtain ⟨g,rfl⟩ := weylHom_surjective b K w
  exact ⟨g.val,monomial_le b K g.property,moves_of_mem g⟩

omit [P.IsReduced] in
private theorem simple_multiple (hμ : μ ≠ 0)
    (hs : ∀ w : P.weylGroup, w • μ ∈ rootCone b ∨ -(w • μ) ∈ rootCone b) :
    ∃ w : P.weylGroup, ∃ i : b.support, ∃ n : ℕ, 0 < n ∧ w • μ = n • P.root i := by
  have h : μ ∈ rootCone b ∨ -μ ∈ rootCone b := by simpa using hs 1
  rcases h with h|h
  · exact to_simple hμ h hs
  obtain ⟨w,i,n,hn,he⟩ := to_simple (neg_ne_zero.mpr hμ) h (fun v => by
    simpa only [smul_neg,neg_neg] using (hs v).symm)
  rw [smul_neg] at he
  refine ⟨weylGroup.ofIdx P i * w,i,n,hn,?_⟩
  rw [mul_smul,← neg_neg (w • μ),he,smul_neg,weylGroup.ofIdx_smul,
    Equiv.reflection_smul,map_nsmul,P.reflection_apply_self,smul_neg,neg_neg]

variable [CharZero K]

theorem adjoint_cone_orbit (ha : A ∈ adjoint b K) (hd : Homogeneous μ A) (hn : A ≠ 0)
    (w : P.weylGroup) : w • μ ∈ rootCone b ∨ -(w • μ) ∈ rootCone b := by
  obtain ⟨g,hg,hw⟩ := adjoint_lift b K w
  exact adjoint_sign (group_adjoint hg ha) (hw.conj hd) (matrix_conj_ne_zero g hn)

theorem adjoint_to_simple (ha : A ∈ adjoint b K) (hd : Homogeneous μ A)
    (hn : A ≠ 0) (hμ : μ ≠ 0) : ∃ w : P.weylGroup, ∃ i : b.support, w • μ = P.root i := by
  obtain ⟨w,i,n,hp,he⟩ := simple_multiple hμ (adjoint_cone_orbit ha hd hn)
  obtain ⟨g,hg,hw⟩ := adjoint_lift b K w
  have hd' := hw.conj hd
  rw [he] at hd'
  obtain ⟨rfl,_⟩ := adjoint_simple (group_adjoint hg ha) hd' (matrix_conj_ne_zero g hn) hp
  exact ⟨w,i,by simpa using he⟩

end GI.Geck.Bruhat
