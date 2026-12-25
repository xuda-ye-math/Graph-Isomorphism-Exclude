module

public import GITheory.Algebra.Finite.Projective
public import Mathlib.GroupTheory.IsPerfect

@[expose] public section

/-!
# Commuting projective lifts on a perfect subgroup

Conjugation acts genuinely on the endomorphism space. A projectively
commuting element acts on the other operator by a scalar. Two such
scalars commute, so every commutator fixes the operator exactly. This
argument does not need to select a scalar character or exclude the
zero-dimensional space.
-/

namespace GI.Position.Batches.Mixed

open GI.FiniteAlgebra Module
open scoped commutatorElement

variable {F H V : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  (ρ : ProjectiveRight F H V) (z : H)

def centralizer : Subgroup H := ρ.conjugation.vectors.stabilizer (ρ.act z).toLinearMap

theorem centralizer_iff (g : H) : g ∈ centralizer ρ z ↔
    ∀ x, ρ.act g (ρ.act z x) = ρ.act z (ρ.act g x) := by
  change ρ.conjugation.act g (ρ.act z).toLinearMap = (ρ.act z).toLinearMap ↔ _
  constructor
  · intro h x
    have he := LinearMap.congr_fun h (ρ.act g x)
    rw [ρ.conjugation_apply,LinearEquiv.symm_apply_apply] at he
    exact he
  · intro h
    apply LinearMap.ext
    intro x
    rw [ρ.conjugation_apply,LinearEquiv.coe_toLinearMap,h,LinearEquiv.apply_symm_apply]

theorem centralizer_symm {g : H} (h : g ∈ centralizer ρ z) : z ∈ centralizer ρ g :=
  (centralizer_iff ρ g z).mpr fun x => ((centralizer_iff ρ z g).mp h x).symm

theorem scalar_action {g : H} (h : Commute g z) :
    ∃ c : F, ρ.conjugation.act g (ρ.act z).toLinearMap = c • (ρ.act z).toLinearMap := by
  obtain ⟨c,hc⟩ := ρ.act_mul z g
  obtain ⟨d,hd⟩ := ρ.act_mul g z
  refine ⟨(↑c⁻¹ : F)*d,LinearMap.ext fun x => ?_⟩
  obtain ⟨y,rfl⟩ := (ρ.act g).surjective x
  rw [ρ.conjugation_apply,LinearEquiv.symm_apply_apply,LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap,mul_smul,← hd,h.eq,hc,← mul_smul,Units.inv_mul,one_smul]

theorem commutator_central {g h : H} (hg : Commute g z) (hh : Commute h z) :
    ⁅g,h⁆ ∈ centralizer ρ z := by
  obtain ⟨c,hc⟩ := scalar_action ρ z hg
  obtain ⟨d,hd⟩ := scalar_action ρ z hh
  let T := (ρ.act z).toLinearMap
  have he : ρ.conjugation.vectors.act T (g*h) = ρ.conjugation.vectors.act T (h*g) := by
    change ρ.conjugation.act (g*h) (ρ.act z).toLinearMap =
      ρ.conjugation.act (h*g) (ρ.act z).toLinearMap
    rw [ρ.conjugation.act_mul,ρ.conjugation.act_mul,hc,hd,map_smul,map_smul,hc,hd,smul_comm]
  change ρ.conjugation.vectors.act T ⁅g,h⁆ = T
  rw [commutatorElement_def,mul_assoc (g*h),← mul_inv_rev,RightAction.act_mul,he,
    RightAction.act_inv]

theorem perfect_central (K : Subgroup H) [Group.IsPerfect K] (h : ∀ g ∈ K, Commute g z) :
    K ≤ centralizer ρ z := by
  conv_lhs => rw [← Subgroup.commutator_eq_self (H := K)]
  exact Subgroup.commutator_le.mpr fun g hg k hk =>
    commutator_central ρ z (h g hg) (h k hk)

end GI.Position.Batches.Mixed
