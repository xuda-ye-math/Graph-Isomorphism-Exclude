module

public import GITheory.Algebra.Finite.LinearAction

@[expose] public section

/-!
# Projective right actions and exact subspace transport

A product of the chosen lifts can differ from the chosen lift of the
product by a nonzero scalar. Conjugation deletes this scalar, even when
the chosen identity lift is not normalized. The image constraint on
endomorphisms embeds the subspace action in this genuine linear action.
-/

namespace GI.FiniteAlgebra

open Module

structure ProjectiveRight (K G V : Type*) [Field K] [Group G] [AddCommGroup V] [Module K V] where
  act : G → V ≃ₗ[K] V
  act_mul : ∀ g h, ∃ c : Kˣ, ∀ v, act (g*h) v = (c : K) • act h (act g v)

namespace ProjectiveRight

variable {K G H V : Type*} [Field K] [Group G] [Group H] [AddCommGroup V] [Module K V]
  (ρ : ProjectiveRight K G V)

def comap (f : H →* G) : ProjectiveRight K H V where
  act h := ρ.act (f h)
  act_mul g h := by rw [map_mul]; exact ρ.act_mul _ _

theorem conj_proportional {e f : V ≃ₗ[K] V} {c : K} (h : ∀ v, e v = c • f v)
    (T : End K V) : e.conj T = f.conj T := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := e.surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, h, h, map_smul,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

theorem conj_mul (g h : G) (T : End K V) :
    (ρ.act (g*h)).conj T = (ρ.act h).conj ((ρ.act g).conj T) := by
  obtain ⟨c,hc⟩ := ρ.act_mul g h
  rw [conj_proportional (f := (ρ.act g).trans (ρ.act h)) hc, ← LinearEquiv.conj_trans]
  rfl

def conjugation : LinearRight K G (End K V) where
  act g := (ρ.act g).conj.toLinearMap
  act_one T := by
    have h := ρ.conj_mul 1 1 T
    rw [one_mul] at h
    exact ((ρ.act 1).conj.injective h).symm
  act_mul := ρ.conj_mul

theorem conjugation_apply (g : G) (T : End K V) (x : V) :
    ρ.conjugation.act g T x = ρ.act g (T ((ρ.act g).symm x)) :=
  LinearEquiv.conj_apply_apply _ _ _

def intoSpace (U : Submodule K V) : Submodule K (End K V) where
  carrier := {T | ∀ x, T x ∈ U}
  zero_mem' _ := U.zero_mem
  add_mem' hf hg x := U.add_mem (hf x) (hg x)
  smul_mem' c _ hf x := U.smul_mem c (hf x)

theorem intoSpace_le {U W : Submodule K V} : intoSpace U ≤ intoSpace W ↔ U ≤ W := by
  constructor
  · intro h x hx
    obtain ⟨Z,hz⟩ := U.exists_isCompl
    have hm : U.projection Z hz ∈ intoSpace W := h (Submodule.projection_apply_mem hz)
    have he := hm x
    rwa [Submodule.projection_apply_of_mem_left hz hx] at he
  · exact fun h _ hf x => h (hf x)

theorem intoSpace_injective : Function.Injective (intoSpace (K := K) (V := V)) := by
  intro U W h
  exact le_antisymm (intoSpace_le.mp h.le) (intoSpace_le.mp h.ge)

theorem intoSpace_map (e : V ≃ₗ[K] V) (U : Submodule K V) :
    intoSpace (U.map e.toLinearMap) = (intoSpace U).map e.conj.toLinearMap := by
  ext T
  constructor
  · intro h
    refine Submodule.mem_map.mpr ⟨e.symm.conj T,?_,?_⟩
    · intro x
      obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp (h (e x))
      change e y = T (e x) at he
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, ← he,
        LinearEquiv.symm_apply_apply]
      exact hy
    · change e.conj (e.symm.conj T) = T
      apply LinearMap.ext
      intro x
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
        LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · intro h
    obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp h
    intro x
    exact Submodule.mem_map.mpr ⟨f (e.symm x),hf _,(LinearEquiv.conj_apply_apply _ _ _).symm⟩

theorem equivariant (U : Submodule K V) (g : G) :
    intoSpace (U.map (ρ.act g).toLinearMap) = ρ.conjugation.subspaces.act (intoSpace U) g :=
  intoSpace_map _ _

def subspaces : RightAction G (Submodule K V) where
  act U g := U.map (ρ.act g).toLinearMap
  act_one U := by
    apply intoSpace_injective
    rw [ρ.equivariant, RightAction.act_one]
  act_mul U g h := by
    apply intoSpace_injective
    rw [ρ.equivariant, ρ.equivariant, ρ.equivariant, RightAction.act_mul]

theorem exact_iff (U W : Submodule K V) (g : G) :
    ρ.conjugation.subspaces.act (intoSpace U) g = intoSpace W ↔
      ρ.subspaces.act U g = W := by
  rw [← ρ.equivariant, intoSpace_injective.eq_iff]
  rfl

end ProjectiveRight

end GI.FiniteAlgebra
