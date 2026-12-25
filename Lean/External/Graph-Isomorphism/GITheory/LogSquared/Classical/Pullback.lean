module

public import GITheory.LogSquared.Classical.Lines

@[expose] public section

/-!
# The central extension attached to a projective right action

Take the pairs of a group element and a compatible linear map.
The projective lift at the identity need not be the identity.
The scalar factor is kept over the original field throughout.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Group J] (Q : ProjectiveRight K J V) (π : G →* J)

theorem unit_factor : ∃ c : Kˣ, ∀ x, Q.act 1 x = (c : K) • x := by
  obtain ⟨a,ha⟩ := Q.act_mul 1 1
  refine ⟨a⁻¹,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := (Q.act 1).surjective x
  have h := ha y
  rw [one_mul] at h
  rw [Units.val_inv_eq_inv_val]
  exact (inv_smul_eq_iff₀ a.ne_zero).mpr h |>.symm

def Align (g : G) (A : V ≃ₗ[K] V) : Prop :=
  ∃ c : Kˣ, ∀ x, Q.act (π g)⁻¹ x = (c : K) • A x

theorem aligned_mul {g h : G} {A B : V ≃ₗ[K] V}
    (ha : Align Q π g A) (hb : Align Q π h B) : Align Q π (g*h) (A*B) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨t,ht⟩ := Q.act_mul (π h)⁻¹ (π g)⁻¹
  refine ⟨t*(b*a),fun x => ?_⟩
  rw [map_mul,mul_inv_rev,ht,hb,map_smul,ha,Units.val_mul,Units.val_mul,
    mul_smul,mul_smul,mul_apply_eq_comp]

theorem aligned_inv {g : G} {A : V ≃ₗ[K] V} (ha : Align Q π g A) :
    Align Q π g⁻¹ A⁻¹ := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨t,ht⟩ := Q.act_mul (π g)⁻¹ (π g)
  obtain ⟨c,hc⟩ := unit_factor Q
  refine ⟨(t*a)⁻¹*c,fun x => ?_⟩
  have e := ht (A.symm x)
  rw [inv_mul_cancel,hc,ha,A.apply_symm_apply,map_smul,← mul_smul] at e
  rw [map_inv,inv_inv,Units.val_mul,mul_smul]
  rw [Units.val_inv_eq_inv_val]
  exact (inv_smul_eq_iff₀ (t*a).ne_zero).mpr e |>.symm

def pullback : Subgroup (G × (V ≃ₗ[K] V)) where
  carrier := {a | Align Q π a.1 a.2}
  one_mem' := by
    change Align Q π 1 1
    simpa only [Align,map_one,inv_one,one_apply_eq_self] using unit_factor Q
  mul_mem' := fun h k => aligned_mul Q π h k
  inv_mem' := fun h => aligned_inv Q π h

def forget : pullback Q π →* G := (MonoidHom.fst _ _).comp (pullback Q π).subtype

theorem onto : Function.Surjective (forget Q π) := by
  intro g
  exact ⟨⟨(g,Q.act (π g)⁻¹),⟨1,fun x => by simp⟩⟩,rfl⟩

theorem central : (forget Q π).ker ≤ Subgroup.center (pullback Q π) := by
  intro z hz
  have he : z.val.1 = 1 := hz
  obtain ⟨a,ha⟩ := z.property
  obtain ⟨c,hc⟩ := unit_factor Q
  have hs (x : V) : (c : K) • x = (a : K) • z.val.2 x := by
    simpa only [he,map_one,inv_one,hc] using ha x
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Subtype.ext
  apply Prod.ext
  · change y.val.1 * z.val.1 = z.val.1 * y.val.1
    rw [he,mul_one,one_mul]
  change y.val.2 * z.val.2 = z.val.2 * y.val.2
  apply LinearEquiv.ext
  intro x
  apply smul_right_injective _ a.ne_zero
  dsimp only
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← map_smul,← hs,← hs,map_smul]

end GI.LogSquared.Classical.Natural
