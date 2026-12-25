module

public import GITheory.Vector.Affine.Principal.Descent
public import GITheory.Vector.Affine.Complement

@[expose] public section

/-!
# Irreducibility after restricting to the kernel of a field action

Normality gives a stable complement, so a proper summand would give a
nonzero nonunit in the new endomorphism field.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open GI.Vector.Affine

theorem simple_on_field [Finite G] [Finite V] {H : Subgroup G} [H.Normal]
    (hs : ρ.Simple) (hD : IsField (ρ.intertwiners H))
    (U : Submodule F V) (hu : StableOn ρ H U) : U = ⊥ ∨ U = ⊤ := by
  obtain ⟨T, ht, h₁, h₂⟩ := (semisimple_normal hs H).complement hu
  have hc : IsCompl U T := ⟨disjoint_iff.mpr h₁, codisjoint_iff.mpr h₂⟩
  let x := U.projection T hc
  have hx : x ∈ ρ.intertwiners H := by
    apply (ρ.intertwines_iff H x).mpr
    intro g hg
    apply LinearMap.ext
    intro v
    obtain ⟨u,hu',w,hw',rfl⟩ := Submodule.mem_sup.mp (h₂.ge (show v ∈ ⊤ from trivial))
    change ρ.act g (U.projection T hc (u+w)) = U.projection T hc (ρ.act g (u+w))
    rw [map_add, Submodule.projection_apply_of_mem_left hc hu',
      Submodule.projection_apply_of_mem_right hc hw', add_zero,
      map_add, map_add, Submodule.projection_apply_of_mem_left hc (hu g hg u hu'),
      Submodule.projection_apply_of_mem_right hc (ht g hg w hw'), add_zero]
  by_cases hz : x = 0
  · left
    refine eq_bot_iff.mpr (fun u hu' => ?_)
    have he : x u = u := Submodule.projection_apply_of_mem_left hc hu'
    rw [hz,LinearMap.zero_apply] at he
    exact he.symm
  · right
    have hn : (⟨x,hx⟩ : ρ.intertwiners H) ≠ 0 :=
      fun he => hz (congrArg Subtype.val he)
    obtain ⟨y,hy⟩ := hD.mul_inv_cancel hn
    have he : x*y.val = 1 := congrArg Subtype.val hy
    refine eq_top_iff.mpr (fun v _ => ?_)
    have hm : (x*y.val) v ∈ U := Submodule.projection_apply_mem hc _
    rwa [he,one_apply_eq_self] at hm

theorem simple_on_ker [Finite G] [Finite V] {D : Subalgebra F (End F V)}
    (hd : ρ.Normalizes D) (hD : IsField D) (hE : ρ.intertwiners ⊤ ≤ D) (hs : ρ.Simple)
    (U : Submodule F V) (hu : StableOn ρ (ρ.fieldAction hd).ker U) :
    U = ⊥ ∨ U = ⊤ := by
  apply ρ.simple_on_field hs _ U hu
  rwa [ρ.descent hd hD hE]

end GI.FiniteAlgebra.LinearRight
