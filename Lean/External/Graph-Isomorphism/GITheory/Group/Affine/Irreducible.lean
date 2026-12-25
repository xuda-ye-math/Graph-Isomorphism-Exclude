module

public import GITheory.Group.Affine.Automorphisms
public import GITheory.Group.Abelian.Subdirect

@[expose] public section

/-!
# Irreducibility of the linear image of an affine primitive group

A subspace invariant under conjugation gives a normal subgroup of the
original group inside the translations. The minimality of the latter
therefore makes the action on them irreducible.
-/

namespace GI

namespace Linear

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]

structure Irreducible (σ : G →* (V ≃ₗ[K] V)) : Prop where
  nontrivial : Nontrivial V
  invariant : ∀ U : Submodule K V, (∀ g : G, ∀ x ∈ U, σ g x ∈ U) → U = ⊥ ∨ U = ⊤

theorem Irreducible.range {σ : G →* (V ≃ₗ[K] V)} (h : Irreducible σ) :
    Irreducible σ.range.subtype where
  nontrivial := h.nontrivial
  invariant U hu := h.invariant U (fun g => hu (σ.rangeRestrict g))

end Linear

namespace Affine

open scoped IsMulCommutative

variable {G : Type*} [Group G] (M : Subgroup G) [M.Normal] [IsMulCommutative M]
    (p : ℕ) [Module (ZMod p) (Additive M)]

def representation : G →* (Additive M ≃ₗ[ZMod p] Additive M) :=
  (automorphisms M p).toMonoidHom.comp MulAut.conjNormal

theorem representation_kernel :
    (representation M p).ker = Subgroup.centralizer (M : Set G) := by
  rw [← Simple.conjugation_kernel (MulEquiv.refl M)]
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact map_eq_one_iff (automorphisms M p) (automorphisms M p).injective

theorem irreducible [Fact p.Prime] (h : MinimalNormal M) :
    Linear.Irreducible (representation M p) := by
  have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr h.nontrivial
  refine ⟨inferInstance,?_⟩
  intro U hu
  let D : Subgroup M := Subgroup.toAddSubgroup.symm U.toAddSubgroup
  have hn : (D.map M.subtype).Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    exact ⟨MulAut.conjNormal g x,hu g (Additive.ofMul x) hx,MulAut.conjNormal_apply _ _⟩
  rcases h.minimal _ hn (Subgroup.map_subtype_le _) with he | he
  · left
    have hd := (D.map_eq_bot_iff_of_injective M.subtype_injective).mp he
    apply U.eq_bot_iff.mpr
    intro x hx
    have hx' : x.toMul ∈ D := hx
    rw [hd,Subgroup.mem_bot] at hx'
    exact Additive.toMul.injective hx'
  · right
    apply Submodule.eq_top_iff'.mpr
    intro x
    exact (Subgroup.mem_map_iff_mem M.subtype_injective).mp
      (show M.subtype x.toMul ∈ D.map M.subtype from he.symm ▸ x.toMul.property)

end Affine

end GI
