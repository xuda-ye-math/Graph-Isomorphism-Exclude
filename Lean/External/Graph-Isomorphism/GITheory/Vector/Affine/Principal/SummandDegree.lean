module

public import GITheory.Vector.Affine.Principal.Summand

@[expose] public section

/-!
# Degree of the commutant on a label summand

Restriction of the original endomorphisms to the summand is injective.
The proof only needs simplicity of the original action and centrality of
the label with respect to those endomorphisms.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

open Solvable

variable {B : Subalgebra F (End F V)} (b : Label B)

theorem part_intertwiner (hle : ρ.intertwiners ⊤ ≤ B) (T : ρ.intertwiners ⊤) (v : part b) :
    T.val v.val ∈ part b := by
  have he : b.val.val * T.val = T.val * b.val.val :=
    congrArg Subtype.val (b.property.2.1 (⟨T.val,hle T.property⟩ : B))
  refine ⟨T.val v.val,?_⟩
  change (b.val.val * T.val) v.val = _
  rw [he, mul_apply_eq_comp,part_fixed b v.property]

theorem degree_part [FiniteDimensional F V] (hs : ρ.Simple) (hle : ρ.intertwiners ⊤ ≤ B)
    {H : Subgroup G} (τ : LinearRight F H (part b))
    (hτ : ∀ g v, (τ.act g v).val = ρ.act g.val v.val) :
    finrank F (ρ.intertwiners ⊤) ≤ finrank F (τ.intertwiners ⊤) := by
  let f : ρ.intertwiners ⊤ →ₗ[F] End F (part b) := {
    toFun T := (T.val.comp (part b).subtype).codRestrict _ (ρ.part_intertwiner b hle T)
    map_add' T S := LinearMap.ext fun _ => Subtype.ext rfl
    map_smul' a T := LinearMap.ext fun _ => Subtype.ext rfl }
  have hf (T : ρ.intertwiners ⊤) (v : part b) : (f T v).val = T.val v.val := rfl
  have hm (T : ρ.intertwiners ⊤) : f T ∈ τ.intertwiners ⊤ := by
    apply (τ.intertwines_iff _ _).mpr
    intro g _
    ext v
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hτ,hf,hf,hτ]
    exact LinearMap.congr_fun ((ρ.intertwines_iff _ _).mp T.property _ (Subgroup.mem_top g.val)) _
  apply LinearMap.finrank_le_finrank_of_injective
    (f := f.codRestrict (τ.intertwiners ⊤).toSubmodule hm)
  intro T S he
  have h : f T = f S := congrArg Subtype.val he
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (part_nonzero b)
  have heq : T.val v = S.val v := congrArg Subtype.val (LinearMap.congr_fun h ⟨v,hv⟩)
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  apply ρ.orbit_forces hs hne
  intro g
  change ((T.val - S.val) * ρ.act g) v = 0
  rw [sub_mul,← (ρ.intertwines_iff _ _).mp T.property g (Subgroup.mem_top _),
    ← (ρ.intertwines_iff _ _).mp S.property g (Subgroup.mem_top _),LinearMap.sub_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, heq,sub_self]

end GI.FiniteAlgebra.LinearRight
