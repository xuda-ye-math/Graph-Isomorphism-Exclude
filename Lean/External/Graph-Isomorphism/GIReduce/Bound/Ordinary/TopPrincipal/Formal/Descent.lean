module

public import GITheory.Algebra.Finite.Projective

@[expose] public section

/-!
# Descent of a projective representation

A right inverse of a quotient homomorphism supplies lifts. Equality in
the quotient suffices to compare their actions by a scalar. No splitting
of the quotient or one-dimensional character of the source is needed.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra

structure Normalized (F H V : Type) [Field F] [Group H] [AddCommGroup V] [Module F V]
    extends ProjectiveRight F H V where
  one : ∀ v, act 1 v = v

namespace Normalized

variable {F H L V : Type} [Field F] [Group H] [Group L] [AddCommGroup V] [Module F V]

def comap (ρ : Normalized F H V) (f : L →* H) : Normalized F L V where
  toProjectiveRight := ρ.toProjectiveRight.comap f
  one v := by change ρ.act (f 1) v = v; rw [map_one,ρ.one]

def linear (ρ : LinearRight F H V) : Normalized F H V where
  act g := LinearEquiv.ofBijective _ (ρ.bijective g)
  act_mul g h := ⟨1,fun x => by
    rw [Units.val_one,one_smul]
    exact ρ.act_mul g h x⟩
  one := ρ.act_one

def trivial (F H V : Type) [Field F] [Group H] [AddCommGroup V] [Module F V] :
    Normalized F H V where
  act _ := LinearEquiv.refl _ _
  act_mul _ _ := ⟨1,fun x => (one_smul F x).symm⟩
  one _ := rfl

variable (ρ : ProjectiveRight F H V)

def identityLift [DecidableEq H] (g : H) : V ≃ₗ[F] V :=
  if g = 1 then LinearEquiv.refl _ _ else ρ.act g

theorem identityLift_eq [DecidableEq H] (g : H) :
    ∃ c : Fˣ, ∀ v, identityLift ρ g v = (c : F) • ρ.act g v := by
  by_cases hg : g = 1
  · subst g
    obtain ⟨c,hc⟩ := ρ.act_mul 1 1
    refine ⟨c,fun v => (ρ.act 1).injective ?_⟩
    rw [identityLift,ite_eq_left rfl,LinearEquiv.refl_apply,map_smul]
    simpa only [one_mul] using hc v
  exact ⟨1,fun v => by rw [identityLift,ite_eq_right hg,Units.val_one,one_smul]⟩

def ofProjective [DecidableEq H] : Normalized F H V where
  act := identityLift ρ
  one v := by rw [identityLift,ite_eq_left rfl,LinearEquiv.refl_apply]
  act_mul g h := by
    obtain ⟨a,ha⟩ := identityLift_eq ρ g
    obtain ⟨b,hb⟩ := identityLift_eq ρ h
    obtain ⟨c,hc⟩ := identityLift_eq ρ (g*h)
    obtain ⟨e,he⟩ := ρ.act_mul g h
    refine ⟨(c*e)*(b*a)⁻¹,fun v => ?_⟩
    rw [hc,he,ha,hb,map_smul,← mul_smul,← mul_smul,← Units.val_mul,
      ← Units.val_mul,← mul_smul,← Units.val_mul,mul_assoc _ b a,inv_mul_cancel_right]

variable (f : H →* L)

/-- The kernel acts projectively trivially on the given vector space. -/
def ScalarKernel : Prop :=
  ∀ k, f k = 1 → ∃ c : Fˣ, ∀ v, ρ.act k v = (c : F) • v

theorem proportional (h : ScalarKernel ρ f) {g k : H} (he : f g = f k) :
    ∃ c : Fˣ, ∀ v, ρ.act g v = (c : F) • ρ.act k v := by
  obtain ⟨a,ha⟩ := h (g*k⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
  obtain ⟨b,hb⟩ := ρ.act_mul (g*k⁻¹) k
  refine ⟨b*a,fun v => ?_⟩
  rw [inv_mul_cancel_right] at hb
  rw [hb,ha,map_smul,Units.val_mul,mul_smul]

variable (s : L → H) (hs : Function.RightInverse s f) (hk : ScalarKernel ρ f)

def descend : ProjectiveRight F L V where
  act l := ρ.act (s l)
  act_mul g h := by
    obtain ⟨a,ha⟩ := proportional ρ f hk (g := s (g*h)) (k := s g*s h)
      (by rw [map_mul,hs _,hs _,hs _])
    obtain ⟨b,hb⟩ := ρ.act_mul (s g) (s h)
    exact ⟨a*b,fun v => by rw [ha,hb,Units.val_mul,mul_smul]⟩

def quotient [DecidableEq L] : Normalized F L V :=
  ofProjective (descend ρ f s hs hk)

theorem quotient_factor [DecidableEq L] (g : H) :
    ∃ c : Fˣ, ∀ v, (quotient ρ f s hs hk).act (f g) v = (c : F) • ρ.act g v := by
  obtain ⟨a,ha⟩ := identityLift_eq (descend ρ f s hs hk) (f g)
  obtain ⟨b,hb⟩ := proportional ρ f hk (hs (f g))
  refine ⟨a*b,fun v => ?_⟩
  change identityLift _ (f g) v = _
  rw [ha,Units.val_mul,mul_smul]
  exact congrArg (fun w => (a : F) • w) (hb v)

end Normalized
end GI.Vector.Coordinates
