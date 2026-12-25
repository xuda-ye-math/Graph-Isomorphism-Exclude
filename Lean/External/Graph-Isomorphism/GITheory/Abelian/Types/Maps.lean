module

public import GITheory.Vector.Affine.Principal.SummandIndex
public import GITheory.Vector.Affine.Complement

@[expose] public section

/-!
# Equivariant maps on subspaces

Linear maps can be given on the ambient coordinate spaces. Equivariance and
kernel conditions matter only on the named source subspace. This convention
also describes quotients of subspaces of a local module that need not split.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module

variable {F G V W X : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup X] [Module F X]

/-- On `U`, the linear map `f` respects the given subgroup action. -/
def Respects (ρ : LinearRight F G V) (σ : LinearRight F G W)
    (H : Subgroup G) (U : Submodule F V) (f : V →ₗ[F] W) : Prop :=
  ∀ g ∈ H, ∀ x ∈ U, f (ρ.act g x) = σ.act g (f x)

variable {ρ : LinearRight F G V} {σ : LinearRight F G W} {τ : LinearRight F G X}
    {H : Subgroup G} {U : Submodule F V} {Y : Submodule F W}
    {f : V →ₗ[F] W} {t : W →ₗ[F] X}

theorem Respects.mono (h : Respects ρ σ H U f) {T : Submodule F V} (ht : T ≤ U) :
    Respects ρ σ H T f :=
  fun g hg x hx => h g hg x (ht hx)

theorem Respects.comp (h : Respects ρ σ H U f) (ht : Respects σ τ H Y t)
    (hm : U.map f ≤ Y) : Respects ρ τ H U (t.comp f) := by
  intro g hg x hx
  rw [LinearMap.comp_apply, h g hg x hx, ht g hg _ (hm ⟨x,hx,rfl⟩)]
  rfl

theorem Respects.map (h : Respects ρ σ H U f) (hu : StableOn ρ H U) :
    StableOn σ H (U.map f) := by
  rintro g hg _ ⟨x,hx,rfl⟩
  exact ⟨_,hu g hg x hx,h g hg x hx⟩

theorem Respects.ker (h : Respects ρ σ H U f) (hu : StableOn ρ H U) :
    StableOn ρ H (U ⊓ f.ker) := by
  intro g hg x hx
  refine ⟨hu g hg x hx.1,LinearMap.mem_ker.mpr ?_⟩
  rw [h g hg x hx.1,LinearMap.mem_ker.mp hx.2,map_zero]

theorem Respects.injective (h : Respects ρ σ H U f) (hu : Constituent ρ H U)
    (hn : U.map f ≠ ⊥) : Set.InjOn f (U : Set V) := by
  have hk : U ⊓ f.ker = ⊥ := (hu.minimal _ (h.ker hu.stable) inf_le_left).resolve_right
    (fun he => hn (bot_unique (Submodule.map_le_iff_le_comap.mpr (he.ge.trans inf_le_right))))
  intro x hx y hy he
  exact sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp hk _ ⟨U.sub_mem hx hy,
    LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])⟩)

/-- Linear extension of the factorization through a restricted image. -/
theorem factor {a : V →ₗ[F] X} (hk : U ⊓ f.ker ≤ a.ker) :
    ∃ b : W →ₗ[F] X, ∀ x ∈ U, b (f x) = a x := by
  let q := f.comp U.subtype
  obtain ⟨l,hl⟩ := q.range.subtype.exists_leftInverse_of_injective q.range.ker_subtype
  obtain ⟨r,hr⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  refine ⟨a.comp (U.subtype.comp (r.comp l)),fun x hx => ?_⟩
  let y : U := ⟨x,hx⟩
  have hlx : l (f x) = q.rangeRestrict y := LinearMap.congr_fun hl (q.rangeRestrict y)
  have he : f (r (l (f x))).val = f x := by
    rw [hlx]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (q.rangeRestrict y))
  have hm : (r (l (f x))).val - x ∈ U ⊓ f.ker :=
    ⟨U.sub_mem (r _).property hx,LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])⟩
  exact sub_eq_zero.mp ((map_sub a _ _).symm.trans (LinearMap.mem_ker.mp (hk hm)))

theorem Respects.factor {a : V →ₗ[F] X} (h : Respects ρ σ H U f) (ha : Respects ρ τ H U a)
    (hu : StableOn ρ H U) (hk : U ⊓ f.ker ≤ a.ker) :
    ∃ b : W →ₗ[F] X, Respects σ τ H (U.map f) b ∧
      (∀ x ∈ U, b (f x) = a x) ∧ (U.map f).map b = U.map a := by
  obtain ⟨b,hb⟩ := Types.factor hk
  refine ⟨b,?_,hb,?_⟩
  · rintro g hg _ ⟨x,hx,rfl⟩
    rw [← h g hg _ hx,hb _ (hu g hg x hx),ha g hg x hx,hb x hx]
  · apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(hb x hx).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,hb x hx⟩

theorem Respects.reverse (h : Respects ρ σ H U f) (hu : StableOn ρ H U)
    (hi : Set.InjOn f (U : Set V)) :
    ∃ b : W →ₗ[F] V, Respects σ ρ H (U.map f) b ∧
      (∀ x ∈ U, b (f x) = x) ∧ (U.map f).map b = U := by
  have hid : Respects ρ ρ H U (LinearMap.id : End F V) := fun _ _ _ _ => rfl
  obtain ⟨b,hb,he,hm⟩ := h.factor hid hu (fun x hx =>
    hi hx.1 U.zero_mem ((LinearMap.mem_ker.mp hx.2).trans (map_zero _).symm))
  rw [Submodule.map_id] at hm
  exact ⟨b,hb,he,hm⟩

end GI.Abelian.Types
