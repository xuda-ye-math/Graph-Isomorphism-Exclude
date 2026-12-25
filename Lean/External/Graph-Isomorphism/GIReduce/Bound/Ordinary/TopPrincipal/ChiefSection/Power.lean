module

public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.LiftSpan
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Normalized
public import Mathlib.Algebra.Group.Submonoid.Finite
public import GITheory.Group.Simple.Permutation

@[expose] public section

/-!
# The commuting algebras of the individual perfect factors

The group elements supported on distinct coordinates commute. Their
lifts commute up to scalars, and perfectness removes these scalars.
The multiplication rule then recovers every lift in the join.
-/

namespace GI.Vector.Coordinates.ChiefSection.Power

open GI.FiniteAlgebra Module

variable {F I T X : Type} [Field F] [DecidableEq I] [Group T] [AddCommGroup X] [Module F X]
    (τ : ProjectiveRight F (I → T) X)

def coordinate (i : I) : ProjectiveRight F T X :=
  τ.comap (MonoidHom.mulSingle (fun _ => T) i)

def component (i : I) := lifts (coordinate τ i)

theorem single_mem (i : I) (t : T) : (τ.act (Pi.mulSingle i t)).toLinearMap ∈ component τ i :=
  lift_mem (coordinate τ i) t

theorem single_faithful
    (hf : ∀ t, (∃ c : Fˣ, ∀ x, τ.act t x = (c : F) • x) → t = 1)
    (i : I) (t : T)
    (h : ∃ c : Fˣ, ∀ x, (coordinate τ i).act t x = (c : F) • x) : t = 1 := by
  have he := congrFun (hf (Pi.mulSingle i t) h) i
  rwa [Pi.mulSingle_eq_same,Pi.one_apply] at he

theorem single_commute [Group.IsPerfect T] (i j : I) (hij : i ≠ j) (t u : T) :
    Commute (τ.act (Pi.mulSingle i t)).toLinearMap (τ.act (Pi.mulSingle j u)).toLinearMap := by
  let L := τ.act (Pi.mulSingle i t)
  have ha (v : T) : ∃ c : Fˣ, L.conj ((coordinate τ j).act v).toLinearMap =
      (c : F) • ((coordinate τ j).act v).toLinearMap := by
    have h := conjugate_lift τ (Pi.mulSingle i t) (Pi.mulSingle j v)
    rw [mul_assoc,← (Pi.mulSingle_commute (f := fun _ => T) hij t v).eq,inv_mul_cancel_left] at h
    exact h
  have he := Normalized.fixes_lifts (coordinate τ j) L ha u
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun he (L x)
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at hx
  exact hx

theorem commute [Group.IsPerfect T] (i j : I) (hij : i ≠ j)
    (a : End F X) (ha : a ∈ component τ i)
    (b : End F X) (hb : b ∈ component τ j) : Commute a b := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb
  rintro _ ⟨u,rfl⟩
  apply Commute.symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha
  rintro _ ⟨t,rfl⟩
  exact (single_commute τ i j hij t u).symm

theorem generates [Finite I]
    (hf : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤) :
    (⨆ i, component τ i) = ⊤ := by
  let A := ⨆ i, component τ i
  let S : Submonoid (I → T) := {
    carrier := {t | (τ.act t).toLinearMap ∈ A}
    one_mem' := by
      obtain ⟨a,h⟩ := identity_lift τ
      change (τ.act 1).toLinearMap ∈ A
      rw [h]
      exact A.smul_mem A.one_mem _
    mul_mem' := by
      intro t u ht hu
      change (τ.act (t*u)).toLinearMap ∈ A
      obtain ⟨a,h⟩ := product_lift τ t u
      rw [h]
      exact A.smul_mem (A.mul_mem hu ht) _ }
  have hs (t : I → T) : t ∈ S := by
    apply Submonoid.pi_mem_of_mulSingle_mem t
    intro i
    exact (le_iSup (component τ) i : component τ i ≤ A) (single_mem τ i (t i))
  have hle : ⊤ ≤ A.toSubmodule := by
    rw [← hf]
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact hs t
  exact top_unique fun x _ => hle (Submodule.mem_top (x := x))

end GI.Vector.Coordinates.ChiefSection.Power
