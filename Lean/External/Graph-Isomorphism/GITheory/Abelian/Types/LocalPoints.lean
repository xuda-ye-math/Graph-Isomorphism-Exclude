module

public import GITheory.Abelian.Types.Kernels

@[expose] public section

/-!
# Local points of a principal layer

A kernel lift fixing one old part acts trivially on its layer. A
supporting incidence therefore implies trivial action on the whole
corresponding isotypic component.
-/

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I X : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    (L : Layer σ ρ H I)

/-- The old local parts, with their pointwise condition. -/
structure LocalPoints (L : Layer σ ρ H I) (X : Type*) where
  points : RightAction G X
  owner : X → I
  moves : ∀ x g, owner (points.act x g) = L.slots.act (owner x) g
  pointwise : ∀ (i : I) (g : H), (∀ x, owner x = i → points.act x g.val = x) →
    ∀ v ∈ L.piece i, σ.act g.val v = v

namespace LocalPoints

variable {L} (D : L.LocalPoints X) [Finite V]

theorem part_fixed (h : Semisimple ρ H) (a : Index ρ H) (g : H) (i : L.Support a)
    (hf : ∀ x, D.owner x = i.val → D.points.act x g.val = x) :
    ∀ v ∈ part a, ρ.act g.val v = v := by
  apply (restrict_kernel (part_stable a) g).mp
  rw [kernel_eq h]
  apply (restrict_kernel _ _).mpr
  obtain ⟨A,hA,_,f,hf',he⟩ := i.property
  intro v hv
  obtain ⟨x,hx,rfl⟩ := he.ge hv
  rw [← hf' g.val g.property x hx,D.pointwise i.val g hf x (hA hx)]

def Site (a : Index ρ H) := {x // Occurs σ (L.piece (D.owner x)) a}

def Carrier := Σ a : Index ρ H, D.Site a

theorem fixes_component [Finite I] (h : Semisimple ρ H) (a : Index ρ H) (g : H)
    (hf : ∀ x : D.Site a, D.points.act x.val g.val = x.val) :
    ∀ v ∈ part a, ρ.act g.val v = v := by
  obtain ⟨i,hi⟩ := L.source.support L.stable a
  apply D.part_fixed h a g ⟨i,hi⟩
  intro x hx
  exact hf ⟨x,by rw [hx]; exact hi⟩

variable [H.Normal]

def transport (hs : Semisimple ρ H) (a : Index ρ H) (g : G) (x : D.Site a) :
    D.Site ((action ρ H).act a g) :=
  ⟨D.points.act x.val g,by rw [D.moves]; exact (L.transport hs _ _ _).mp x.property⟩

end LocalPoints

end GI.Abelian.Types.Layer
