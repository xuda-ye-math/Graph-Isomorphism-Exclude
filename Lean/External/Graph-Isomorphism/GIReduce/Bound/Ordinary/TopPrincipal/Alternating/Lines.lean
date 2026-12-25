module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.DualLift
public import Mathlib.GroupTheory.IsPerfect

@[expose] public section

/-!
# A common scalar on all invariant dual lines

A lift of an element of the perfect subgroup can be chosen in
the derived subgroup of its inverse image. Such lifts fix every
invariant form pointwise.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating

open GI.FiniteAlgebra GI.Abelian.Letters Module
open scoped commutatorElement

variable {F H V : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
  (ρ : ProjectiveRight F H V) (S : Subgroup H)

def Line (φ : Dual F V) : Prop := ∀ g ∈ S, ∃ a : Fˣ, ∀ v, φ (ρ.act g v) = (a : F) • φ v

def annihilator : Submodule F V where
  carrier := {v | ∀ φ, Line ρ S φ → φ v = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy φ h := by rw [map_add,hx φ h,hy φ h,add_zero]
  smul_mem' a _ hx φ h := by rw [map_smul,hx φ h,smul_zero]

theorem mem_annihilator (v : V) :
    v ∈ annihilator ρ S ↔ ∀ φ, Line ρ S φ → φ v = 0 := Iff.rfl

theorem fixed_lifts {φ : Dual F V} (hφ : Line ρ S φ) :
    let L := dualLift ρ
    let T := S.comap L.q
    ⁅T,T⁆ ≤ (MulAction.stabilizer (End F (Dual F V))ˣ φ).comap L.f := by
  intro L T
  have eigen (x : lifts ρ) (hx : x ∈ T) : ∃ a : Fˣ, (L.f x).val φ = (a : F) • φ := by
    obtain ⟨a,ha⟩ := hφ _ hx
    obtain ⟨c,hc⟩ := lift_factor ρ x
    refine ⟨c⁻¹*a,?_⟩
    ext v
    have he := (hc φ v).symm.trans (ha v)
    change ((L.f x).val φ) v = ((c⁻¹*a : Fˣ) : F) • φ v
    rw [Units.val_mul,mul_smul,← he,← mul_smul,← Units.val_mul,
      inv_mul_cancel,Units.val_one,one_smul]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨a,ha⟩ := eigen x⁻¹ (T.inv_mem hx)
  obtain ⟨c,hc⟩ := eigen y⁻¹ (T.inv_mem hy)
  have he : (L.f (x⁻¹*y⁻¹)).val φ = (L.f (y⁻¹*x⁻¹)).val φ := by
    rw [map_mul,map_mul,Units.val_mul,Units.val_mul,mul_apply_eq_comp,mul_apply_eq_comp,
      hc,ha,map_smul,map_smul,hc,ha,smul_comm]
  change (L.f ⁅x,y⁆).val φ = φ
  rw [commutatorElement_def,mul_assoc (x*y),map_mul,Units.val_mul,mul_apply_eq_comp,he,
    ← mul_apply_eq_comp,← Units.val_mul,← map_mul,← mul_inv_rev,mul_inv_cancel,map_one]
  rfl

theorem uniform_scalar [Group.IsPerfect S] (g : H) (hg : g ∈ S) :
    ∃ c : Fˣ, ∀ φ, Line ρ S φ → ∀ v, φ (ρ.act g v) = (c : F) • φ v := by
  let L := dualLift ρ
  let T := S.comap L.q
  have hq : Function.Surjective L.q := fun x => ⟨L.rep x,L.section_eq x⟩
  have he : ⁅T,T⁆.map L.q = S := by
    rw [Subgroup.map_commutator,Subgroup.map_comap_eq_self_of_surjective hq,
      Subgroup.commutator_eq_self]
  obtain ⟨x,hx,rfl⟩ := (show g ∈ ⁅T,T⁆.map L.q by rwa [he])
  obtain ⟨c,hc⟩ := lift_factor ρ x
  refine ⟨c,fun φ hφ v => ?_⟩
  have hf : (L.f x).val φ = φ := fixed_lifts ρ S hφ hx
  exact (hc φ v).trans (by rw [show ((dualLift ρ).f x).val φ = φ from hf])

theorem scalar_mod [Group.IsPerfect S] (g : H) (hg : g ∈ S) :
    ∃ c : Fˣ, ∀ v, ρ.act g v - (c : F) • v ∈ annihilator ρ S := by
  obtain ⟨c,hc⟩ := uniform_scalar ρ S g hg
  exact ⟨c,fun v φ hφ => by rw [map_sub,map_smul,hc φ hφ,sub_self]⟩

end GI.Vector.Coordinates.Alternating
