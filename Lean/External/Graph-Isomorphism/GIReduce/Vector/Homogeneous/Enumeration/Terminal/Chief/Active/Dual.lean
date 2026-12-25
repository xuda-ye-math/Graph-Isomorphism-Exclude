module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Prescribed

@[expose] public section

/-!
# Testing a quotient by products of two lifts

The linear forms invariant up to scalar on a perfect subgroup are
exactly the forms that agree on the products of each two operators in
both orders. Thus an endomorphism kills the canonical kernel if and
only if it equalizes all these products. No inverses are needed for
this test, and the choice of scalars in the two lifts is immaterial.
-/

noncomputable section

namespace GI.Vector.Coordinates.Alternating

open GI.FiniteAlgebra Module
open scoped commutatorElement

variable {F H V : Type} [Field F] [Group H] [AddCommGroup V] [Module F V]
    (ρ : ProjectiveRight F H V) (S : Subgroup H) [Group.IsPerfect S]

theorem line_iff_products (φ : Dual F V) :
    Line ρ S φ ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ v, φ (ρ.act x (ρ.act y v)) = φ (ρ.act y (ρ.act x v)) := by
  constructor
  · intro h x hx y hy v
    obtain ⟨a,ha⟩ := h x hx
    obtain ⟨b,hb⟩ := h y hy
    rw [ha,hb,hb,ha,smul_comm]
  intro h g hg
  let L := dualLift ρ
  let T := S.comap L.q
  have fix : ⁅T,T⁆ ≤ (MulAction.stabilizer (End F (Dual F V))ˣ φ).comap L.f := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    have comm (u : lifts ρ) (hu : u ∈ T) (w : lifts ρ) (hw : w ∈ T) :
        (L.f (u*w)).val φ = (L.f (w*u)).val φ := by
      rw [map_mul,map_mul,Units.val_mul,Units.val_mul,mul_apply_eq_comp,mul_apply_eq_comp]
      obtain ⟨a,ha⟩ := lift_factor ρ u
      obtain ⟨b,hb⟩ := lift_factor ρ w
      apply LinearMap.ext
      intro v
      apply smul_right_injective _ a.ne_zero
      apply smul_right_injective _ b.ne_zero
      change (b : F) • (a : F) • ((L.f u).val ((L.f w).val φ)) v =
        (b : F) • (a : F) • ((L.f w).val ((L.f u).val φ)) v
      rw [← ha,← hb,h _ hw _ hu,smul_comm (b : F),← hb,← ha]
    change (L.f ⁅x,y⁆).val φ = φ
    rw [commutatorElement_def,mul_assoc (x*y),map_mul,Units.val_mul,mul_apply_eq_comp,
      comm _ (T.inv_mem hx) _ (T.inv_mem hy),← mul_apply_eq_comp,← Units.val_mul,
      ← map_mul,← mul_inv_rev,mul_inv_cancel,map_one]
    rfl
  have hq : Function.Surjective L.q := fun a => ⟨L.rep a,L.section_eq a⟩
  have he : ⁅T,T⁆.map L.q = S := by
    rw [Subgroup.map_commutator,Subgroup.map_comap_eq_self_of_surjective hq,
      Subgroup.commutator_eq_self]
  obtain ⟨u,hu,rfl⟩ := (show g ∈ ⁅T,T⁆.map L.q by rwa [he])
  obtain ⟨a,ha⟩ := lift_factor ρ u
  have hf : ((dualLift ρ).f u).val φ = φ := fix hu
  exact ⟨a,fun v => (ha φ v).trans (by rw [hf])⟩

theorem kills_iff_products (A : End F V) :
    (∀ v ∈ annihilator ρ S, A v = 0) ↔
      ∀ x ∈ S, ∀ y ∈ S,
        A * (ρ.act x).toLinearMap * (ρ.act y).toLinearMap =
          A * (ρ.act y).toLinearMap * (ρ.act x).toLinearMap := by
  constructor
  · intro h x hx y hy
    apply LinearMap.ext
    intro v
    apply sub_eq_zero.mp
    change A (ρ.act x (ρ.act y v)) - A (ρ.act y (ρ.act x v)) = 0
    rw [← map_sub]
    apply h
    intro φ hφ
    rw [map_sub,(line_iff_products ρ S φ).mp hφ _ hx _ hy,sub_self]
  intro h v hv
  by_contra hn
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one F hn
  have hl : Line ρ S (φ.comp A) := by
    apply (line_iff_products ρ S _).mpr
    exact fun x hx y hy z => congrArg φ (LinearMap.congr_fun (h x hx y hy) z)
  exact one_ne_zero (hφ.symm.trans (hv _ hl))

end GI.Vector.Coordinates.Alternating
