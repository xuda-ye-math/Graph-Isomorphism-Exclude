module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Stationary
public import GITheory.Group.Simple.Factors

@[expose] public section

/-!
# Inner motion on a selected matrix factor

Conjugation by the layer lift preserves the single-coordinate matrix
algebra. It is trivial on the whole algebra precisely when the inner
element of this coordinate is the identity.
-/

noncomputable section

namespace GI.Vector.Coordinates.ChiefSection.Power.MatrixFactor

open GI.FiniteAlgebra Module

variable {F I T X : Type} [Field F] [DecidableEq I] [Group T] [AddCommGroup X] [Module F X]
    {τ : ProjectiveRight F (I → T) X} {i : I} (B : MatrixFactor τ i)
    (L : X ≃ₗ[F] X) (u : T)
    (hn : ∀ t, ∃ c : Fˣ, L.conj (τ.act (Pi.mulSingle i t)).toLinearMap =
      (c : F) • (τ.act (Pi.mulSingle i (u⁻¹*t*u))).toLinearMap)

include hn

theorem conj_mem (A : End F (Fin B.n → F)) : L.conj (B.sub A) ∈ B.sub.range := by
  have ha : A ∈ Submodule.span F (Set.range fun t => (B.action.act t).toLinearMap) := by
    rw [B.full]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨t,rfl⟩ := hb
    obtain ⟨c,hc⟩ := hn t
    refine ⟨(c : F) • (B.action.act (u⁻¹*t*u)).toLinearMap, ?_⟩
    change B.sub ((c : F) • (B.action.act (u⁻¹*t*u)).toLinearMap) = _
    rw [map_smul,B.apply,B.apply,hc]
  | zero => rw [map_zero,map_zero]; exact B.sub.range.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add,map_add]
    exact B.sub.range.add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul,map_smul]
    exact B.sub.range.toSubmodule.smul_mem a hx

theorem conj_trivial [Group.IsPerfect T] (hu : u = 1) (A : End F (Fin B.n → F)) :
    L.conj (B.sub A) = B.sub A := by
  have he : L.conj.toLinearMap.comp B.sub.toLinearMap = B.sub.toLinearMap := by
    apply LinearMap.ext_on_range B.full
    intro t
    change L.conj (B.sub _) = B.sub _
    rw [B.apply]
    apply Normalized.fixes_lifts (coordinate τ i) L
    intro a
    have h := hn a
    rw [hu,inv_one,one_mul,mul_one] at h
    exact h
  exact LinearMap.congr_fun he A

theorem trivial_of_conj [Group.IsPerfect T] [IsSimpleGroup T]
    (hf : ∀ t, (∃ c : Fˣ, ∀ x, τ.act t x = (c : F) • x) → t = 1)
    (fix : ∀ A, L.conj (B.sub A) = B.sub A) : u = 1 := by
  apply Subgroup.mem_bot.mp
  rw [← GI.Simple.center_bot]
  apply Subgroup.mem_center_iff.mpr
  intro t
  obtain ⟨c,hc⟩ := hn t
  have he := fix (B.action.act t).toLinearMap
  rw [B.apply,hc] at he
  have h : t = u⁻¹*t*u :=
    Normalized.detects (coordinate τ i) (single_faithful τ hf i)
      ⟨c,fun v => LinearMap.congr_fun he.symm v⟩
  rw [mul_assoc,eq_inv_mul_iff_mul_eq] at h
  exact h.symm

end GI.Vector.Coordinates.ChiefSection.Power.MatrixFactor
