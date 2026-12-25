module

public import GITheory.Group.Linear.Blocks

@[expose] public section

/-!
# Maximal annihilators of commuting operators

For a commuting family of linear operators, each maximal annihilator
of a nonzero vector determines a nonzero common kernel. Every nonzero
vector in that kernel has exactly the chosen annihilator. An operator
distinguishing two such kernels preserves every kernel, vanishes on
one of the two and acts injectively on the other.
-/

namespace GI.Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Operators (H : Subgroup (V ≃ₗ[K] V)) where
  family : Set (Module.End K V)
  stable : ∀ g : H, ∀ f ∈ family, g.val.conj f ∈ family
  commute : ∀ f ∈ family, ∀ u ∈ family, f * u = u * f

namespace Operators

variable {H : Subgroup (V ≃ₗ[K] V)} (S : Operators H)

def ann (x : V) : Set (Module.End K V) := {f | f ∈ S.family ∧ f x = 0}

def candidates : Set (Set (Module.End K V)) := S.ann '' {x | x ≠ 0}

def pieces : Set (Set (Module.End K V)) :=
  {a | Maximal (fun b => b ∈ S.candidates) a}

theorem finite [Finite V] : S.pieces.Finite :=
  ((Set.toFinite _).image S.ann).subset (fun _ ha => ha.1)

theorem exists_piece [Finite V] {x : V} (hx : x ≠ 0) :
    ∃ a : S.pieces, S.ann x ⊆ a.val := by
  let C := {b | b ∈ S.candidates ∧ S.ann x ⊆ b}
  have hf : C.Finite := ((Set.toFinite _).image S.ann).subset (fun _ hb => hb.1)
  obtain ⟨a,ha⟩ := hf.exists_maximal ⟨S.ann x,⟨x,hx,rfl⟩,Set.Subset.rfl⟩
  exact ⟨⟨a,ha.1.1,fun b hb he => ha.2 ⟨hb,ha.1.2.trans he⟩ he⟩,ha.1.2⟩

def space (a : S.pieces) : Submodule K V where
  carrier := {x | S.ann x ⊇ a.val}
  zero_mem' := by
    intro f hf
    obtain ⟨x,_,he⟩ := a.property.1
    exact ⟨(show f ∈ S.ann x from he.symm ▸ hf).1,map_zero _⟩
  add_mem' := by
    intro x y hx hy f hf
    exact ⟨(hx hf).1,by rw [map_add,(hx hf).2,(hy hf).2,add_zero]⟩
  smul_mem' := by
    intro c x hx f hf
    exact ⟨(hx hf).1,by rw [map_smul,(hx hf).2,smul_zero]⟩

theorem mem_space (a : S.pieces) (x : V) :
    x ∈ S.space a ↔ a.val ⊆ S.ann x := Iff.rfl

theorem nontrivial (a : S.pieces) : Nontrivial (S.space a) := by
  obtain ⟨x,hx,he⟩ := a.property.1
  exact ⟨⟨⟨x,(S.mem_space _ _).mpr he.ge⟩,0,fun h => hx (congrArg Subtype.val h)⟩⟩

theorem ann_eq {a : S.pieces} {x : V} (hx : x ∈ S.space a) (hne : x ≠ 0) :
    S.ann x = a.val :=
  Set.Subset.antisymm (a.property.2 ⟨x,hne,rfl⟩ hx) hx

theorem preserved {f : Module.End K V} (hf : f ∈ S.family) (a : S.pieces)
    {x : V} (hx : x ∈ S.space a) : f x ∈ S.space a := by
  intro u hu
  refine ⟨(hx hu).1,?_⟩
  rw [← mul_apply_eq_comp,S.commute u (hx hu).1 f hf,mul_apply_eq_comp,
    (hx hu).2,map_zero]

theorem separates {a b : S.pieces} (hne : a ≠ b) :
    ∃ f ∈ S.family, (∀ x ∈ S.space b, f x = 0) ∧
      (∀ x ∈ S.space a, f x = 0 → x = 0) := by
  have h : ¬ b.val ⊆ a.val := fun hs =>
    hne (Subtype.ext (Set.Subset.antisymm (b.property.2 a.property.1 hs) hs))
  obtain ⟨f,hf,hf'⟩ := Set.not_subset.mp h
  have hm := (S.space b).zero_mem
  refine ⟨f,(hm hf).1,fun _ hx => (hx hf).2,?_⟩
  intro x hx he
  by_contra hn
  apply hf'
  rw [← S.ann_eq hx hn]
  exact ⟨(hm hf).1,he⟩

end Operators
end GI.Linear
