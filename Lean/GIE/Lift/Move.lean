module

public import GIE.Lift.Signature

@[expose] public section

/-! # A map that is exact only modulo the old classes is sufficient -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Transport GIE.Occurrences GIE.Records GIE.Records.Weighted

variable {n m k t : ℕ}
open GIE.Closure

namespace Scene

variable {A B : Scene n} {w p : Maps n} {P Q : Relation (Fin n)}

theorem mass_preserved (h : Matches A B p) (he : Equivalence P) (e : Preserves p Q P)
    (a : ∀ i, P (w i) (p i)) (x y : Fin n) (d : Bits) :
    Closure.mass Q B.arc x y d = Closure.mass P A.arc (p x) (w y) d := by
  apply through p
  intro z
  rw [e,h.arc,block_eq he (a y)]

theorem Matches.follows (h : Matches A B p) (he : Equivalence P) (e : Preserves p Q P)
    (a : ∀ i, P (w i) (p i)) (x : Fin n) :
    signature A.arc A.arc P (p x) = act (width n) w (signature A.arc B.arc Q x) := by
  refine Prod.ext ?_ rfl
  apply stamp_map (P := test A.arc A.arc P (p x)) (Q := test A.arc B.arc Q x) (w := w)
  intro r y
  have u : P (p x) (w y) ↔ Q x y := by
    rw [e]
    exact ⟨fun b => he.trans b (a y), fun b => he.trans b (he.symm (a y))⟩
  simp only [test,u,← mass_preserved h he e a]

def partition (A : Scene n) (t d : ℕ) :=
  rounds (step A.arc t) (start A.color A.seed) d

theorem equiv (A : Scene n) (t d : ℕ) : Equivalence (A.partition t d) := valid _ _ _ _ _

theorem Matches.moves (h : Matches A B p) (t d : ℕ) :
    Preserves p (B.partition t d) (A.partition t d) :=
  rounds_map p h.color h.arc h.seed t d

end Scene

structure Stage where
  n : ℕ
  k : ℕ
  t : ℕ
  bound : 5 ≤ t
  old : Candidate.Pool n t
  F : Fin n → Label (k*n)
  G : Fin n → Label (k*n)

namespace Stage

variable (q : Stage) (S : CoprimeSolver)

def batch (a : Candidate q.n q.t) : Batch := ⟨q.n,q.k,q.t,q.bound,a,q.F,q.G⟩

def output : Candidate.Pool q.n q.t := q.old.bind (fun a => (q.batch a).next S)

theorem short : Candidate.short (q.output S) := by
  unfold output
  cases q.old with
  | none => intro c h; cases h
  | some a => exact (q.batch a).short S

theorem cover {p w : Maps q.n} (hw : w ∈ Candidate.members q.old)
    (h : ∀ i, q.F (p i) = act q.k w (q.G i)) :
    ∃ u ∈ Candidate.members (q.output S),
      ∀ i, split q.t (fun x y => q.F x = q.F y) (u i) (p i) := by
  unfold output
  cases e : q.old with
  | none => rw [e] at hw; exact hw.elim
  | some a =>
    rw [e] at hw
    exact (q.batch a).cover S hw h

end Stage

end GIE.Lift
