module

public import GITheory.LogSquared.Classical.CentralProjection
public import GITheory.LogSquared.Classical.Unique
public import Mathlib.GroupTheory.Subgroup.Simple

@[expose] public section

/-!
# Parabolic parameters and detection in a simple central quotient

For the selected central element only one value of the commutator
pairing is needed. Its image in the simple quotient must be nontrivial.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Multiplicative

theorem moved_of_simple {H S R : Type*} [Group H] [Group S] [Group R]
    [Group.IsPerfect H] [IsSimpleGroup S] (f : H →* S) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center H) (ρ : H →* R) (hr : ρ ≠ 1)
    (z : H) (hz : f z ≠ 1) : ρ z ≠ 1 := by
  intro he
  have : (ρ.ker.map f).Normal := Subgroup.Normal.map inferInstance f hf
  have ht : ρ.ker.map f = ⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
    intro hb
    have h : f z ∈ ρ.ker.map f := ⟨z,he,rfl⟩
    exact hz (show f z ∈ (⊥ : Subgroup S) from hb ▸ h)
  have central (x y : H) : ρ x * ρ y = ρ y * ρ x := by
    obtain ⟨a,ha,h⟩ := (show f x ∈ ρ.ker.map f from ht.symm ▸ Subgroup.mem_top _)
    have hx : x * a⁻¹ ∈ Subgroup.center H :=
      hk (by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel])
    have e := congrArg ρ (Subgroup.mem_center_iff.mp hx y)
    simp only [map_mul,map_inv,MonoidHom.mem_ker.mp ha,inv_one,mul_one] at e
    exact e.symm
  have top : (⊤ : Subgroup H) ≤ ρ.ker := by
    rw [← Group.IsPerfect.commutator_eq_top,commutator_eq_closure,Subgroup.closure_le]
    intro g hg
    obtain ⟨x,y,rfl⟩ := mem_commutatorSet_iff.mp hg
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact central x y
  exact hr (MonoidHom.ext fun g => top (Subgroup.mem_top g))

structure Parameters {H L : Type*} [Group H] [Group L] (κ : L →* H)
    (U Z : Type*) [AddCommGroup U] [AddCommGroup Z] where
  center : Multiplicative Z →* H
  row : U → H
  c : U →+ U →+ Z
  test : Multiplicative Z
  shift : L → (U ≃+ U)
  commute : ∀ u z, row u * center z = center z * row u
  multiply : ∀ u v, row u * row v = center (ofAdd (c u v)) * row (u+v)
  central : ∀ l z, κ l * center z = center z * κ l
  transport : ∀ l u, κ l * row u = row (shift l u) * κ l
  hit : ∀ u : U, u ≠ 0 → ∃ v, ofAdd (c v u - c u v) = test

variable {K H L U Z : Type*} [Field K] [Group H] [Group L] [AddCommGroup U] [AddCommGroup Z]
    {κ : L →* H} (P : Parameters κ U Z) (χ : Multiplicative Z →* Kˣ) (hχ : χ P.test ≠ 1)

def Parameters.data : Data U Z K where
  c := P.c
  χ := χ
  detect u hu := by
    obtain ⟨v,hv⟩ := P.hit u hu
    exact ⟨v,by rw [hv]; exact hχ⟩

end GI.LogSquared.Classical.Twist.Data
