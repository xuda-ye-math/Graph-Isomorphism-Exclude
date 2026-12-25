module

public import GITheory.Abelian.Types.Table
public import GITheory.Abelian.Types.Child

@[expose] public section

/-!
# A homogeneous representation and a system of blocks

A partition is recorded by projections, making it possible to work
directly on the given vector space. A system for a subgroup additionally
commutes with every endomorphism intertwining that subgroup. This last
condition will be verified for grouped isotypic components.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

structure Partition (ρ : LinearRight F G V) (I : Type) where
  τ : RightAction G I
  cut : I → End F V
  nonzero : ∀ i, cut i ≠ 0
  fixed : ∀ i x, cut i (cut i x) = cut i x
  orthogonal : ∀ i j, i ≠ j → ∀ x, cut i (cut j x) = 0
  separate : ∀ x y, (∀ i, cut i x = cut i y) → x = y
  move : ∀ i g x, cut (τ.act i g) (ρ.act g x) = ρ.act g (cut i x)

structure System (ρ : LinearRight F G V) (K : Subgroup G) (I : Type)
    extends Partition ρ I where
  commute : ∀ i T, T ∈ ρ.intertwiners K → ∀ x, cut i (T x) = T (cut i x)

/-- A simple kernel model and an equivariant identification of its copies.
The inverse in the formula converts the left representation to a right action. -/
structure Model (ρ : LinearRight F G V) (K : Subgroup G) where
  U : Type
  [add : AddCommGroup U]
  [module : Module F U]
  σ : K →* (U ≃ₗ[F] U)
  simple : GI.Linear.Irreducible σ
  l : ℕ
  pos : 0 < l
  e : (Fin l → U) ≃ₗ[F] V
  equivariant : ∀ (k : K) x, e (fun j => σ k⁻¹ (x j)) = ρ.act k.val (e x)

attribute [instance] Model.add Model.module

namespace Partition

variable (S : Partition ρ I)

abbrev W (i : I) := (S.cut i).range

def column (i : I) : V →ₗ[F] S.W i := (S.cut i).rangeRestrict

theorem fixed_of_mem {i : I} {v : V} (hv : v ∈ S.W i) : S.cut i v = v := by
  obtain ⟨x,rfl⟩ := hv
  exact S.fixed i x

theorem mem_iff (i : I) (v : V) : v ∈ S.W i ↔ S.cut i v = v :=
  ⟨S.fixed_of_mem,fun he => ⟨v,he⟩⟩

theorem column_val (i : I) (x : V) : (S.column i x).val = S.cut i x := rfl

theorem column_fixed (i : I) (x : S.W i) : S.column i x.val = x :=
  Subtype.ext (S.fixed_of_mem x.property)

theorem killed {i j : I} (h : i ≠ j) {v : V} (hv : v ∈ S.W j) :
    S.cut i v = 0 := by
  obtain ⟨x,rfl⟩ := hv
  exact S.orthogonal i j h x

theorem nontrivial (i : I) : Nontrivial (S.W i) :=
  Submodule.nontrivial_iff_ne_bot.mpr (fun h => S.nonzero i (LinearMap.range_eq_bot.mp h))

theorem moved (i : I) (g : G) {x : V} (hx : x ∈ S.W i) : ρ.act g x ∈ S.W (S.τ.act i g) := by
  rw [S.mem_iff,S.move,S.fixed_of_mem hx]

theorem map_eq (i : I) (g : G) : (S.W i).map (ρ.act g) = S.W (S.τ.act i g) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact S.moved i g hx
  intro y hy
  have h := S.moved _ g⁻¹ hy
  rw [RightAction.act_inv] at h
  exact ⟨_,h,ρ.vectors.inv_act y g⟩

theorem stable (i : I) : GI.Vector.Affine.StableOn ρ (S.τ.stabilizer i) (S.W i) := by
  intro g hg x hx
  have h := S.moved i g hx
  change S.τ.act i g = i at hg
  rwa [hg] at h

abbrev blockAction (i : I) := Types.restrict (S.stable i)

theorem blockAction_val (i : I) (g : S.τ.stabilizer i) (x : S.W i) :
    ((S.blockAction i).act g x).val = ρ.act g.val x.val := rfl

end Partition
end GI.Vector.Homogeneous.Split
