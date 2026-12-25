module

public import GIE.Routes.Charges

@[expose] public section

/-! # Truncating an arm at a visited bag -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}

structure Line (G : SimpleGraph V) where
  base : V
  tip : V
  walk : G.Walk base tip
  dest : Finset V

namespace Line
variable {p q : Line G}

abbrev cost (M : Finset (Finset V)) (p : Line G) := (charges M p.walk).length

def visit (p : Line G) (D : Finset V) := ∃ x ∈ p.walk.support, x ∈ D

def disjoint (p q : Line G) := ∀ x ∈ p.walk.support, x ∉ q.walk.support

def compatible (p q : Line G) := p.dest ≠ q.dest ∧ p.disjoint q

theorem compatible.swap (h : compatible p q) : compatible q p :=
  ⟨h.1.symm,fun _ a b => h.2 _ b a⟩

def prior (M : Finset (Finset V)) (p : Line G) (D : Finset V) :=
  ∃ x ∈ D, (charges M p.walk).getLast? = some x

theorem prior_unique (w : Bags G U M) (a : A ∈ M) (b : B ∈ M)
    (u : prior M p A) (v : prior M p B) : A = B := by
  obtain ⟨x,c,s⟩ := u
  obtain ⟨y,d,t⟩ := v
  obtain rfl := Option.some.inj (s.symm.trans t)
  exact w.unique a b c d

structure Valid (U : Finset V) (M : Finset (Finset V)) (x : V) (p : Line G) : Prop where
  source : p.base = x
  sub : ∀ y ∈ p.walk.support, y ∈ U
  bag : p.dest ∈ M
  endAt : p.tip ∈ p.dest

structure Clip (M : Finset (Finset V)) (p q : Line G) : Prop where
  sub : q.walk.support ⊆ p.walk.support
  save : cost M q ≤ cost M p
  strict : p.dest ≠ q.dest → cost M q < cost M p
  origin : p.dest ≠ q.dest → cost M p ≤ cost M q + 1 → prior M p q.dest

theorem Valid.truncate (h : Valid U M x p) (w : Bags G U M) (a : D ∈ M)
    (l : y ∈ p.walk.support) (u : y ∈ D) :
    ∃ q, Valid U M x q ∧ q.dest = D ∧ q.tip = y ∧ Clip M p q := by
  obtain ⟨v,r,e⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp l
  have b : v.support ⊆ p.walk.support := by
    rw [e]
    exact fun _ c => (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (.inl c)
  let q : Line G := ⟨p.base,y,v,D⟩
  have z (d : p.dest ≠ D) : p.tip ∉ D := disjoint_left.mp (w.apart _ h.bag _ a d) h.endAt
  refine ⟨q,⟨h.source,fun i m => h.sub i (b m),a,u⟩,rfl,rfl,⟨b,?_,?_,?_⟩⟩
  · change (charges M v).length ≤ (charges M p.walk).length
    rw [e,charges_append,List.length_append]
    omega
  · intro d
    unfold cost
    rw [e]
    exact (last w a u (z d) v r).1
  · intro d s
    unfold prior
    unfold cost at s
    rw [e] at s ⊢
    exact (last w a u (z d) v r).2 s

end Line

end GIE.Routes
