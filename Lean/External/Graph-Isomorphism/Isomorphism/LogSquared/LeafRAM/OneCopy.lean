module

public import GIReduce.Bound.Ordinary.Elementary.Origin
public import GITheory.Algebra.Finite.Scalar.Algebra
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

/-! # A simple subquotient of several copies occurs in one coordinate -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace GI.Vector.Source

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {H D E V W I : Type} [Group H] [Group D] [Group E]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D V} {σ : LinearRight (ZMod p) E W}

/-- The map only needs to be equivariant on its domain. An action of the
target group may be given by arbitrary lifts on the source. -/
def Follows (ρ : LinearRight (ZMod p) D V) (σ : LinearRight (ZMod p) E W)
    (U : Submodule (ZMod p) (I → V)) (L : (I → V) →ₗ[ZMod p] W) (d : D) (e : E) : Prop :=
  ∀ x ∈ U, (fun i => ρ.act d (x i)) ∈ U ∧ L (fun i => ρ.act d (x i)) = σ.act e (L x)

structure Copies (I : Type) (ρ : LinearRight (ZMod p) D V) (σ : LinearRight (ZMod p) E W) where
  domain : Submodule (ZMod p) (I → V)
  project : (I → V) →ₗ[ZMod p] W
  onto : domain.map project = ⊤
  lift : ∀ e : E, ∃ d : D, Follows ρ σ domain project d e ∧ Follows ρ σ domain project d⁻¹ e⁻¹

namespace Copies

variable (C : Copies I ρ σ)

def supported (s : Finset I) : Submodule (ZMod p) (I → V) where
  carrier := {x | x ∈ C.domain ∧ ∀ i ∉ s, x i = 0}
  zero_mem' := ⟨C.domain.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hs⟩ ⟨hy,ht⟩
    exact ⟨C.domain.add_mem hx hy,fun i h => by simp [hs i h,ht i h]⟩
  smul_mem' := by
    rintro a x ⟨hx,hs⟩
    exact ⟨C.domain.smul_mem a hx,fun i h => by simp [hs i h]⟩

theorem supported_lift {d : D} {e : E} (s : Finset I)
    (h : Follows ρ σ C.domain C.project d e) :
    Follows ρ σ (C.supported s) C.project d e := by
  intro x hx
  obtain ⟨hd,he⟩ := h x hx.1
  exact ⟨⟨hd,fun i hi => by simp only [hx.2 i hi,map_zero]⟩,he⟩

theorem full (hs : σ.Simple) (s : Finset I) {x} (hx : x ∈ C.supported s)
    (hn : C.project x ≠ 0) : (C.supported s).map C.project = ⊤ := by
  have ha : ∀ e, ((C.supported s).map C.project).map (σ.act e) ≤ (C.supported s).map C.project := by
    rintro e _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨d,h,_⟩ := C.lift e
    exact ⟨_,C.supported_lift s h v hv⟩
  refine (hs _ ha).resolve_left ?_
  intro h
  have hm : C.project x ∈ (C.supported s).map C.project := ⟨x,hx,rfl⟩
  rw [h,Submodule.mem_bot] at hm
  exact hn hm

/-- A minimum support has a nonzero image and deleting any coordinate
annihilates it. Simplicity makes the image the entire target. -/
theorem coordinate [Fintype I] [Nontrivial W] (hs : σ.Simple) :
    ∃ (s : Finset I) (i : I), (C.supported s).map C.project = ⊤ ∧
      ∀ x ∈ C.supported s, ∀ y ∈ C.supported s, x i = y i → C.project x = C.project y := by
  classical
  let A := fun n : ℕ => ∃ s : Finset I, s.card = n ∧ ∃ x ∈ C.supported s, C.project x ≠ 0
  have ex : ∃ n, A n := by
    obtain ⟨w,hw⟩ := exists_ne (0 : W)
    obtain ⟨x,hx,rfl⟩ := C.onto.ge (Submodule.mem_top (x := w))
    exact ⟨_,Finset.univ,rfl,x,⟨hx,fun i h => (h (Finset.mem_univ i)).elim⟩,hw⟩
  obtain ⟨s,sz,x,hx,hn⟩ := Nat.find_spec ex
  have ne : s.Nonempty := by
    by_contra he
    have hz : x = 0 := funext fun i => hx.2 i fun hi => he ⟨i,hi⟩
    exact hn (by rw [hz,map_zero])
  obtain ⟨i,hi⟩ := ne
  refine ⟨s,i,C.full hs s hx hn,?_⟩
  intro y hy z hz he
  have h : y-z ∈ C.supported (s.erase i) := by
    refine ⟨C.domain.sub_mem hy.1 hz.1,?_⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      exact sub_eq_zero.mpr he
    · have hj' : j ∉ s := fun hj' => hj (Finset.mem_erase.mpr ⟨hji,hj'⟩)
      exact sub_eq_zero.mpr ((hy.2 j hj').trans (hz.2 j hj').symm)
  by_contra hn'
  have lt : (s.erase i).card < Nat.find ex := (Finset.card_erase_lt_of_mem hi).trans_eq sz
  exact Nat.find_min ex lt ⟨_,rfl,_,h,by rwa [map_sub,sub_ne_zero]⟩

end Copies

end GI.Vector.Source
