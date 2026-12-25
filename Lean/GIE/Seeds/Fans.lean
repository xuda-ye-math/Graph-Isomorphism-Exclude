module

public import GIE.Seeds.Zone
public import GIE.Drawing.Arms

@[expose] public section

/-! # Disjoint paths from a block to a whole color class of middle vertices -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

open GIE.Drawing

variable {P} {j k : ℕ}

structure Fan (P : Setup n) (k : ℕ) (D M : Finset (Fin n)) (x : Fin n)
    (X : Finset (Fin n)) (f : Fin n → Finset (Fin n)) : Prop where
  atGate : x ∈ D ∩ P.gates k
  width : X.card = P.t
  target : X ⊆ M
  inside : ∀ u ∈ X, f u ⊆ P.zone k D \ M
  apart : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → Disjoint (f u) (f v)
  route : ∀ u ∈ X, Arm P.G x u (f u)

theorem Leg.fan (a : P.Leg k j y z) (s : P.Minimum k)
    (l : 0 < j) (r : 2*j ≤ k) (b : D ∈ P.blocks) :
    ∃ x X f, P.Fan k D (P.role z) x X f := by
  obtain ⟨x,h⟩ := P.ample b a.start
  obtain ⟨d,u⟩ := mem_inter.mp h
  obtain ⟨e,g⟩ := P.coh.links (P.in_role.mp u).symm
  have m := a.transfer (g z).1
  obtain ⟨W,F,p,c,w⟩ := m.band s l (by omega)
  obtain ⟨X,q,v,t⟩ := p.full P.ht
  have into : ∀ ⦃u v⦄, port P.G.Adj (P.fiber x (e z)) W F u v →
      v ∈ P.zone k D \ P.role z ∧ P.G.Adj u v := by
    intro u v h
    obtain ⟨i,m',l',n⟩ := w _ h.2.1 h.2.2.2.1
    exact ⟨mem_sdiff.mpr ⟨in_zone.mpr ⟨_,_,n,m',by omega,(P.identify b d).2⟩,
      a.shorter s r n l'⟩,h.2.2.2.2⟩
  obtain ⟨f,T,A⟩ := arms (A := {x}) t into (fun _ h => ⟨_,mem_singleton_self _,c _ h⟩)
  refine ⟨x,X,T,⟨mem_inter.mpr ⟨d,m.gate⟩,v,?_,A.sub,A.apart,?_⟩⟩
  · intro u h
    exact P.in_role.mpr (P.coh.start (P.coh.swap
      ((P.in_fiber.mp (q h)).trans (g z).1.symm)))
  · intro u h
    exact mem_singleton.mp (A.base u h) ▸ A.path u h

end Setup

end GIE.Seeds
