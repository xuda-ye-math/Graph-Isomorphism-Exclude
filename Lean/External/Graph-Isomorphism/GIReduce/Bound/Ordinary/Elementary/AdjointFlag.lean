module

public import GIReduce.Bound.Ordinary.Elementary.FlagSource
public import GITheory.Algebra.Finite.Affine.Window

@[expose] public section

/-!
# Detecting an adjoint section on two orbits

First filter the endomorphisms in the domain of the given section
by requiring them to vanish on a term of the source filtration.
Take an adjacent pair where the section first becomes visible.
Then filter their values on the earlier term by a second copy of
the source filtration. The resulting two adjacent pairs detect the
entire simple image. No choice of complements or eigenvectors enters.
-/

namespace GI.Vector.Source.Origin

open GI.FiniteAlgebra GI.Vector.Affine GI.Abelian.Types Module

variable {p : ℕ} [Fact p.Prime] {H D V X W : Type} [Group H] [Group D]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D V} {σ : LinearRight (ZMod p) D W}
    (S : Origin H ρ) (π : H →* Equiv.Perm X)

private theorem jump (Q : List X → Prop) (l : List X) (h : ¬ Q []) (hl : Q l) :
    ∃ x l, ¬ Q l ∧ Q (x::l) := by
  induction l with
  | nil => exact (h hl).elim
  | cons x l ih =>
    by_cases hq : Q l
    · exact ih hq
    exact ⟨x,l,hq,hl⟩

variable (A : Submodule (ZMod p) (End (ZMod p) V))
    (f : End (ZMod p) V →ₗ[ZMod p] W)

def domain (l : List X) := A ⊓ window (S.flag π l) ⊥

def block (x : X) (l m : List X) :=
  S.domain π A (x::l) ⊓ window (S.flag π l) (S.flag π m)

theorem block_stable (hA : StableOn ρ.onEnd ⊤ A) (x : X) (l m : List X) :
    StableOn ρ.onEnd ⊤ (S.block π A x l m) := by
  rintro d hd T ⟨⟨hT,hx⟩,ht⟩
  have hi := Subgroup.mem_top d⁻¹
  refine ⟨⟨hA d hd T hT,?_⟩,?_⟩
  · intro v hv
    rw [ρ.onEnd_apply,Submodule.mem_bot]
    have he := hx _ (S.stable π _ d⁻¹ hi v hv)
    rw [Submodule.mem_bot] at he
    rw [he,map_zero]
  · intro v hv
    rw [ρ.onEnd_apply]
    exact S.stable π _ d hd _ (ht _ (S.stable π _ d⁻¹ hi v hv))

theorem first_jump (hπ : Function.Injective π) (r : List X) (hr : ∀ x, x ∈ r)
    (hf : A.map f ≠ ⊥) :
    ∃ x l, (S.domain π A l).map f = ⊥ ∧ (S.domain π A (x::l)).map f ≠ ⊥ := by
  have hi : S.domain π A [] = ⊥ := by
    apply bot_unique
    rintro T ⟨_,hT⟩
    apply LinearMap.ext
    intro v
    exact hT _ ((S.initial π).ge (Submodule.mem_top (x := v)))
  have he : S.domain π A r = A := by
    apply le_antisymm inf_le_left
    intro T hT
    refine ⟨hT,?_⟩
    intro v hv
    rw [S.terminal π hπ r hr,Submodule.mem_bot] at hv
    rw [hv,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨x,l,h₁,h₂⟩ :=
    jump (fun l => (S.domain π A l).map f ≠ ⊥) r (by simp [hi]) (he.symm ▸ hf)
  exact ⟨x,l,not_not.mp h₁,h₂⟩

theorem second_jump (hπ : Function.Injective π) (r : List X) (hr : ∀ x, x ∈ r)
    (x : X) (l : List X) (hl : (S.domain π A l).map f = ⊥)
    (hx : (S.domain π A (x::l)).map f ≠ ⊥) :
    ∃ y m, (S.block π A x l m).map f ≠ ⊥ ∧ (S.block π A x l (y::m)).map f = ⊥ := by
  have hi : S.block π A x l [] = S.domain π A (x::l) := by
    apply le_antisymm inf_le_left
    exact fun T ht => ⟨ht,fun _ _ => (S.initial π).ge Submodule.mem_top⟩
  have he : S.block π A x l r ≤ S.domain π A l := by
    rintro T ⟨⟨ht,_⟩,hb⟩
    exact ⟨ht,fun v hv => (S.terminal π hπ r hr).le (hb v hv)⟩
  exact jump (fun m => (S.block π A x l m).map f = ⊥) r
    (by rw [hi]; exact hx) (bot_unique ((Submodule.map_mono he).trans hl.le))

end GI.Vector.Source.Origin
