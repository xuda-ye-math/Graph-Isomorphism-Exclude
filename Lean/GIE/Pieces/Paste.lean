module

public import GIE.Pieces.Patch

@[expose] public section

/-! # The pasted bijection preserves all edges, including edges across a boundary -/

noncomputable section
namespace GIE.Pieces.Cut

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

variable {A B : Cut n} {p q : Maps n} {x y i j : Fin n}

theorem changeMap {U V : Mark n} (h : MapsTo U V p) (w : ∀ x, V x → q x = p x) :
    MapsTo U V q := by
  intro x
  constructor
  · intro u
    let y := p⁻¹ (q x)
    have v : V y := (h.symm (q x)).mpr u
    have e : y = x := q.injective ((w y v).trans (by simp [y]))
    exact e ▸ v
  · intro u
    rw [w x u]
    exact (h x).mpr u

namespace Patch

variable (a : Patch A B p)

theorem paint (u : B.piece.inside x) :
    A.piece.color (a.image x) = B.piece.color x := by
  by_cases hx : B.core x
  · rw [a.core hx]
    exact a.base.color x hx
  · have w : B.field (B.tag x) x := ⟨⟨u,hx⟩,rfl⟩
    rw [a.outside w]
    exact (a.iso _ (field_live w)).color x (.inl w)

theorem along (u : B.rest x) (v : B.piece.inside y) (e : B.piece.graph.Adj x y) :
    A.piece.graph.Adj (a.image x) (a.image y) := by
  have hx : (B.child (B.tag x)).inside x := .inl ⟨u,rfl⟩
  have hy : (B.child (B.tag x)).inside y := by
    by_cases h : B.core y
    · exact .inr ⟨h,x,⟨u,rfl⟩,e.symm⟩
    · exact .inl ⟨⟨v,h⟩,adjacent ⟨v,h⟩ u e.symm⟩
  rw [a.child (owner u) hx,a.child (owner u) hy]
  exact ((a.iso _ (owner u)).edge x y hx hy).mpr e

theorem edge (u : B.piece.inside x) (v : B.piece.inside y) (e : B.piece.graph.Adj x y) :
    A.piece.graph.Adj (a.image x) (a.image y) := by
  by_cases hx : B.core x
  · by_cases hy : B.core y
    · rw [a.core hx,a.core hy]
      exact (a.base.edge x y hx hy).mpr e
    · exact (a.along ⟨v,hy⟩ u e.symm).symm
  · exact a.along ⟨u,hx⟩ v e

theorem full (u : B.piece.inside x) (v : B.piece.inside y) :
    A.piece.graph.Adj (a.image x) (a.image y) ↔ B.piece.graph.Adj x y := by
  refine ⟨fun e => ?_,a.edge u v⟩
  have h := a.symm.edge (a.inside u) (a.inside v) e
  rwa [a.back u,a.back v] at h

theorem paste (a : Patch A B p) :
    ∃ q, A.piece.Iso B.piece q ∧ ∀ x, B.core x → q x = p x := by
  obtain ⟨q,m,w⟩ := extend a.onVertices
  have eq (x) (v : B.piece.inside x) : q x = a.image x := w ⟨x,v⟩
  have c (x) (h : B.core x) := (eq x (B.sub x h)).trans (a.core h)
  refine ⟨q,⟨m,changeMap a.base.mark (fun x h => c x (B.seed x h)),?_,?_⟩,c⟩
  · intro x u
    rw [eq x u]
    exact a.paint u
  · intro x y u v
    rw [eq x u,eq y v]
    exact a.full u v

end Patch

end GIE.Pieces.Cut
