module

public import GIE.Packing.Partition

@[expose] public section

/-! # Biregularity on the outside classes and the transfer of connectivity -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow GIE.Closure
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z u v : V} {t h : ℕ}
variable {A B : Finset V}
variable [DecidableEq V]
namespace Partition
variable (p : Partition G t)

def colors := (univ.filter p.outside).image p.cell

theorem represented : A ∈ p.colors ↔ ∃ x, p.outside x ∧ p.cell x = A := by
  simp [colors]

theorem member (a : p.outside x) : p.cell x ∈ p.colors := p.represented.mpr ⟨_,a,rfl⟩

theorem outer (a : x ∈ region p.colors) : p.outside x := by
  obtain ⟨A,u,m⟩ := mem_region.mp a
  obtain ⟨y,b,rfl⟩ := p.represented.mp u
  exact p.stays b (p.mem.mp m)

theorem network : Network G p.colors t := by
  constructor
  · intro A a
    obtain ⟨x,h,rfl⟩ := p.represented.mp a
    exact (p.large h).le
  · intro A a B b z u v
    obtain ⟨x,h,rfl⟩ := p.represented.mp a
    obtain ⟨y,k,rfl⟩ := p.represented.mp b
    exact p.same (p.equiv.trans (p.mem.mp u) (p.equiv.symm (p.mem.mp v)))
  · intro A a B b m
    obtain ⟨x,h,rfl⟩ := p.represented.mp a
    obtain ⟨y,k,rfl⟩ := p.represented.mp b
    obtain ⟨i,u,j,v,e⟩ := m
    have w : flip G.Adj = G.Adj := funext fun _ => funext fun _ =>
      propext ⟨fun h => SimpleGraph.Adj.symm h,fun h => SimpleGraph.Adj.symm h⟩
    exact spread (p.regular h k) (by rw [w]; exact p.regular k h) u v e

theorem connect (h : p.joins x y) : Connect G p.colors (p.cell x) (p.cell y) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ a ih =>
    exact ih.tail ⟨p.member a.1,p.member a.2.1,u,p.self _,v,p.self _,a.2.2⟩

end Partition

end GIE.Packing
