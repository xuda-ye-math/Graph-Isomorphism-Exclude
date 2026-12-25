module

public import GIE.Seeds.Layers

@[expose] public section

/-! # Private interiors of short arms and a common bound for both orientations -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

def zone (k : ℕ) (D : Finset (Fin n)) := univ.filter fun u =>
  ∃ x i, P.Leg k i x u ∧ 0 < i ∧ 2*i < k ∧ P.part x = D

def doors (k : ℕ) (D : Finset (Fin n)) := univ.filter fun u =>
  ∃ x ∈ D, x ∈ P.gates k ∧ P.G.Adj x u

def inbound (k : ℕ) (D : Finset (Fin n)) (x y : Fin n) :=
  y ∈ P.zone k D ∧ P.G.Adj x y

abbrev send (k : ℕ) (D : Finset (Fin n)) := Routable (P.inbound k D) (P.doors k D)

abbrev fails (k : ℕ) (D S : Finset (Fin n)) := denied (P.inbound k D) (P.doors k D) S

variable {P} {i j k : ℕ}

@[simp] theorem in_zone : u ∈ P.zone k D ↔
    ∃ x i, P.Leg k i x u ∧ 0 < i ∧ 2*i < k ∧ P.part x = D := by simp [zone]

@[simp] theorem in_doors : u ∈ P.doors k D ↔
    ∃ x ∈ D, x ∈ P.gates k ∧ P.G.Adj x u := by simp [doors]

theorem Minimum.private_zone (s : P.Minimum k) (a : z ∈ P.zone k D) (b : z ∈ P.zone k E) :
    D = E := by
  obtain ⟨x,i,l,_,u,rfl⟩ := in_zone.mp a
  obtain ⟨y,j,r,_,v,rfl⟩ := in_zone.mp b
  exact (l.unique s r (by omega)).1

theorem Minimum.no_gate (s : P.Minimum k) (a : z ∈ P.zone k D) : z ∉ P.gates k := by
  obtain ⟨x,i,l,b,u,rfl⟩ := in_zone.mp a
  exact fun g => l.outside s b (by omega) (gate_member g)

theorem Leg.shorter (a : P.Leg k i x z) (s : P.Minimum k) (h : 2*i ≤ k)
    (l : P.Leg k j u v) (m : j < i) (r : v ∈ P.role z) : False := by
  obtain ⟨f,d⟩ := P.coh.links (P.in_role.mp r).symm
  have t := a.transfer (d x).2
  exact m.ne (l.unique s t (by omega)).2

theorem Leg.local_loss (a : P.Leg k i x z) (s : P.Minimum k) (u : 0 < i) (v : 2*i ≤ k+1)
    (r : 2 ≤ k) (link : P.send k (P.part x) S) :
    Loss (P.fiber x z) ((P.fiber x z).filter (P.fails k (P.part x) S)) P.t S.card := by
  obtain ⟨W,F,q,d,w⟩ := a.band s u (by omega)
  apply q.denials P.ht _ _ link
  · intro m n h
    obtain ⟨j,c,b,t⟩ := w _ h.2.1 h.2.2.2.1
    exact ⟨in_zone.mpr ⟨_,_,t,c,by omega,rfl⟩,h.2.2.2.2⟩
  · exact fun y hy => in_doors.mpr ⟨x,P.self (P.belong a.start).1,a.gate,d y hy⟩

end Setup

end GIE.Seeds
