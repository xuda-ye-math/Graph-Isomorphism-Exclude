module

public import GIE.Packing.Chain

@[expose] public section

/-! # Deleting a small separator cannot split the fixed vertices -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {A B C S T W X Y Z : Finset V} {x y z : V} {j k t : ℕ}
variable {D E F L M : Finset (Finset V)}

variable [Fintype V]

namespace Partition
variable (p : Partition G t)

/-- The endpoints are fixed, so when a path crosses a run of nontrivial
cells its first and last edges are complete to the respective cells. -/
theorem intact (z : Z.card < t) (clear : ∀ x, p.closed x → x ∉ Z)
    (step : ∀ x ∈ S, ∀ y, p.active y → G.Adj x y → y ∈ S ∪ Z)
    (conn : Relation.ReflTransGen (fun i j => p.active i ∧ p.active j ∧ G.Adj i j) x y)
    (cx : p.closed x) (sx : x ∈ S) (cy : p.closed y) : y ∈ S := by
  let Guide (y : V) := (p.closed y ∧ y ∈ S) ∨
    (p.outside y ∧ ∃ A ∈ p.colors, A ⊆ S ∪ Z ∧ Connect G p.colors A (p.cell y))
  suffices g : Guide y from g.elim And.right (fun e => (e.1.2 cy.2).elim)
  clear cy
  have leave {v u : V} (cv : p.closed v) (sv : v ∈ S) (a : p.active u)
      (e : G.Adj v u) : Guide u := by
    by_cases d : p.closed u
    · exact .inl ⟨d,(mem_union.mp (step v sv u a e)).resolve_right (clear _ d)⟩
    have q : p.outside u := ⟨a,fun h => d ⟨a,h⟩⟩
    exact .inr ⟨q,_,p.member q,fun w m =>
      step v sv w (p.stays q (p.mem.mp m)).1 (p.all q cv e _ m),.refl⟩
  induction conn with
  | refl => exact .inl ⟨cx,sx⟩
  | @tail i j _ e ih =>
    rcases ih with ⟨f,a⟩ | ⟨o,A,b,l,h⟩
    · exact leave f a e.2.1 e.2.2
    by_cases d : p.closed j
    · obtain ⟨u,q⟩ := p.network.survive b (p.member o) h z
        (fun x hx y hy => step x hx y (p.outer hy).1) l
      have a := (p.all o d e.2.2.symm u (mem_inter.mp q).2).symm
      exact .inl ⟨d,(mem_union.mp (step u (mem_inter.mp q).1 _ d.1 a)).resolve_right (clear _ d)⟩
    have q : p.outside j := ⟨e.2.1,fun h => d ⟨e.2.1,h⟩⟩
    exact .inr ⟨q,A,b,l,h.tail ⟨p.member o,p.member q,i,p.self _,j,p.self _,e.2.2⟩⟩

end Partition

end GIE.Packing
