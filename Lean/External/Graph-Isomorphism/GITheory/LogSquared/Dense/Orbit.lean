module

public import GITheory.LogSquared.Dense.Transfer

@[expose] public section

/-!
# A large direction space fills its hyperplane under irreducibility
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
variable {G : Type} [Group G] (ρ : G →* V ≃ₗ[F] V)

def SimpleAction : Prop :=
  ∀ U : Submodule F V, (∀ g : G, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤

variable {ρ} (h : SimpleAction ρ) {f : V →ₗ[F] F} (hf : f ≠ 0)

include h hf in
theorem detects (x : V) (hx : x ≠ 0) : ∃ g : G, pull ρ g f x ≠ 0 := by
  let K : Submodule F V := ⨅ g : G, LinearMap.ker (pull ρ g f)
  have hk (v : V) : v ∈ K ↔ ∀ g : G, pull ρ g f v = 0 := Submodule.mem_iInf _
  have hi : ∀ g : G, ∀ v ∈ K, ρ g v ∈ K := by
    intro g v hv
    apply (hk _).mpr
    intro a
    have he := (hk v).mp hv (g⁻¹*a)
    rwa [← pull_mul,pull_apply,inv_inv] at he
  by_contra! he
  rcases h K hi with hb | ht
  · have hy := (hk x).mpr he
    rw [hb] at hy
    exact hx hy
  apply hf
  ext v
  have hv := (hk v).mp (by rw [ht]; exact Submodule.mem_top) 1
  rwa [pull_one] at hv

include h in
theorem fills [FiniteDimensional F V] (hp : 0 < finrank F (directions ρ f)) :
    (⨆ g, directions ρ (pull ρ g f)) = ⊤ := by
  let D := fun g => directions ρ (pull ρ g f)
  have hi : ∀ g : G, ∀ x ∈ (⨆ a, D a : Submodule F V), ρ g x ∈ (⨆ a, D a : Submodule F V) := by
    intro g
    suffices he : (⨆ a, D a : Submodule F V).map (ρ g).toLinearMap ≤ ⨆ a, D a from
      fun _ hx => he ⟨_,hx,rfl⟩
    rw [Submodule.map_iSup]
    refine iSup_le fun a => le_trans ?_ (le_iSup D (g*a))
    rintro _ ⟨x,hx,rfl⟩
    have he := conjugate ρ (show x ∈ directions ρ (pull ρ a f) from hx) g
    rwa [pull_mul] at he
  refine (h _ hi).resolve_left fun he => ?_
  have hb := le_iSup D 1
  rw [he] at hb
  have hz := Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr hb)
  exact hp.ne' ((orbit_rank ρ 1 f).symm.trans hz)

include h hf in
theorem hyperplane [FiniteDimensional F V]
    (hs : 2 * finrank F V < 3 * finrank F (directions ρ f)) :
    directions ρ f = LinearMap.ker f := by
  have hw : Spread (fun g => directions ρ (pull ρ g f)) (fun g => pull ρ g f)
      (finrank F (directions ρ f)) :=
    ⟨fun g => orbit_rank ρ g f,hs,detects h hf,fun i j _ hx hk =>
      forward ρ ((orbit_rank ρ i f).trans (orbit_rank ρ j f).symm) hx hk⟩
  have hb := hw.bound 1
  rw [fills h (by omega : 0 < finrank F (directions ρ f)),finrank_top] at hb
  have hl := Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hf)
  exact Submodule.eq_of_le_of_finrank_le (fun _ hx => hx.1) (by omega)

end GI.LogSquared.Dense
