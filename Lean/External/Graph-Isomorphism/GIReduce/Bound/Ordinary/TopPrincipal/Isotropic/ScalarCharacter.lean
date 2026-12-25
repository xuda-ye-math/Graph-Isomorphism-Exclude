module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.ProfileProduct
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Lift

@[expose] public section

/-!
# The scalar character attached to an isotropic profile

Write q for the size of the original field. Raising a projective
representative to q - 1 kills the ambiguity in the choice of scalar
and gives a scalar operator. In an isotropic profile these scalars,
raised to the profile weight, define a conjugation-invariant character.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

variable {K V M G : Type} [Field K] [Finite K] [Group M] [Group G]
    [AddCommGroup V] [Module K V] {τ : ProjectiveRight K M V} {r : ℕ}

theorem power_unit (a : Kˣ) : (a : K) ^ (Nat.card K - 1) = 1 := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ a.ne_zero

omit [Finite K] in
theorem scalar_eq [Nontrivial V] {a b : K}
    (h : a • (1 : End K V) = b • (1 : End K V)) : a = b :=
  smul_left_injective K (one_ne_zero : (1 : End K V) ≠ 0) h

theorem normalized_scalar [Nontrivial V] (A B : End K V)
    (e : V ≃ₗ[K] V) (u a b : Kˣ)
    (he : e.conj A = (u : K) • B)
    (ha : A ^ (Nat.card K - 1) = (a : K) • (1 : End K V))
    (hb : B ^ (Nat.card K - 1) = (b : K) • (1 : End K V)) : a = b := by
  have hc : e.conjAlgEquiv K A = (u : K) • B := he
  have hp := congrArg (e.conjAlgEquiv K) ha
  rw [map_pow,map_smul,map_one,hc,smul_pow,power_unit,one_smul,hb] at hp
  exact Units.ext (smul_left_injective K (one_ne_zero : (1 : End K V) ≠ 0) hp.symm)

namespace Chief

variable [Nontrivial M] [Fact r.Prime] (H : Chief τ r)

include H in
theorem scalar_order (x : M) :
    ∃ a : Kˣ, lift τ x ^ (Nat.card K - 1) = (a : K) • (1 : End K V) := by
  have : Nontrivial V := H.nontrivial
  obtain ⟨c,hc⟩ := H.scalar_pow x
  obtain ⟨k,hk⟩ := H.divides
  exact ⟨c^k,by rw [hk,pow_mul,hc,smul_pow,one_pow,Units.val_pow_eq_pow_val]⟩

variable [FiniteDimensional K V] (w : Profile) (hw : r ∣ w.dot w)
    (a : M → Kˣ) (ha : ∀ x, lift τ x ^ (Nat.card K - 1) = (a x : K) • (1 : End K V))

include H hw ha in
theorem scalar_mul (x y : M) :
    a (x*y) ^ w.weight = a x ^ w.weight * a y ^ w.weight := by
  have : Nontrivial V := H.nontrivial
  have : Nontrivial (FourthPower.Space K V) := finrank_pos_iff.mp
    (by rw [FourthPower.dimension]; exact pow_pos (finrank_pos_iff.mpr inferInstance) _)
  have hs := H.relation x y
  have hc := hs.isotropic hw (lift_ne τ y) (H.scalar_pow x)
  have hn : H.phase x y ≠ 0 := by
    intro hz
    have hp := hs.root (lift_ne τ y) (H.scalar_pow x)
    rw [hz,zero_pow (Fact.out : r.Prime).ne_zero] at hp
    exact zero_ne_one hp
  obtain ⟨u,hu⟩ := multiply τ x y
  rw [H.abelian y x] at hu
  obtain ⟨b,hb⟩ := w.op_product hs hn hu
  have hp := congrArg (fun T => T ^ (Nat.card K - 1)) hb
  rw [hc.mul_pow,w.op_scalar_power (ha x),w.op_scalar_power (ha y),
    smul_mul_assoc,mul_smul_comm,one_mul,smul_pow,power_unit,one_smul,
    w.op_scalar_power (ha (x*y)),← mul_smul] at hp
  apply Units.ext
  rw [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
  exact scalar_eq (V := FourthPower.Space K V) hp.symm

include H hw ha in
theorem scalar_character :
    ∃ χ : M →* Kˣ, ∀ x, χ x = a x ^ w.weight := by
  let hm := H.scalar_mul w hw a ha
  have he := hm 1 1
  rw [one_mul] at he
  let χ : M →* Kˣ := {
    toFun x := a x ^ w.weight
    map_one' := mul_left_cancel (he.symm.trans (mul_one _).symm)
    map_mul' := hm }
  exact ⟨χ,fun _ => rfl⟩

end Chief

end GI.Vector.Coordinates.Isotropic

