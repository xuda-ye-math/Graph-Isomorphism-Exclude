module

public import GIE.Lift.Move

@[expose] public section

/-! # From a seed action to a candidate correct on every singleton -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Transport GIE.Occurrences GIE.Records GIE.Records.Weighted

variable {n m k t : ℕ}
open GIE.Closure

structure Expansion where
  n : ℕ
  t : ℕ
  bound : 5 ≤ t
  A : Scene n
  B : Scene n
  seed : Candidate.Pool n t

namespace Expansion

variable (u : Expansion) (S : CoprimeSolver)

def first : Stage := ⟨u.n,1,u.t,u.bound,u.seed,u.A.mark,u.B.mark⟩

def more (i : ℕ) (r : Candidate.Pool u.n u.t) : Stage :=
  ⟨u.n,Scene.width u.n,u.t,u.bound,r,
    Scene.signature u.A.arc u.A.arc (u.A.partition u.t i),
    Scene.signature u.A.arc u.B.arc (u.B.partition u.t i)⟩

def state : ℕ → Candidate.Pool u.n u.t
  | 0 => u.first.output S
  | i+1 => (u.more i (state i)).output S

theorem bounded (i : ℕ) : Candidate.short (u.state S i) := by
  cases i <;> rw [state] <;> exact Stage.short _ _

def output := u.state S (u.n*u.n)

theorem short : Candidate.short (u.output S) := bounded _ _ _

variable {u} {p : Maps u.n}

theorem tracks (h : u.A.Matches u.B p)
    (a : ∃ w ∈ Candidate.members u.seed, ∀ i, u.B.seed i → w i = p i) (i : ℕ) :
    ∃ w ∈ Candidate.members (u.state S i), ∀ j, u.A.partition u.t i (w j) (p j) := by
  induction i with
  | zero =>
    obtain ⟨w,hw,e⟩ := a
    obtain ⟨v,hv,g⟩ := u.first.cover S (p := p) (w := w) hw (h.initial e)
    rw [state]
    exact ⟨v,hv,fun j => Scene.mark_equal (A := u.A) (g j).1⟩
  | succ i ih =>
    obtain ⟨w,hw,e⟩ := ih
    let y := u.more i (u.state S i)
    have he := u.A.equiv u.t i
    obtain ⟨v,hv,g⟩ := y.cover S (p := p) (w := w) hw (h.follows he (h.moves u.t i) e)
    rw [state]
    refine ⟨v,hv,?_⟩
    have b : (fun x z => y.F x = y.F z) = refine u.A.arc (u.A.partition u.t i) :=
      Scene.signature_equal he
    rw [b] at g
    exact g

theorem complete (h : u.A.Matches u.B p)
    (a : ∃ w ∈ Candidate.members u.seed, ∀ i, u.B.seed i → w i = p i) :
    ∃ w ∈ Candidate.members (u.output S),
      ∀ j, cl u.B.color u.B.arc u.t u.B.seed j → w j = p j := by
  obtain ⟨w,hw,e⟩ := tracks S h a (u.n*u.n)
  refine ⟨w,hw,fun j hj => ?_⟩
  have m := maps p h.color h.arc h.seed u.t
  have b := (named p m j).mp hj
  apply Eq.symm
  apply b
  apply (valid_final _ _ _ _).symm
  simpa only [final,Scene.partition,Nat.card_prod,Nat.card_fin] using
    (show u.A.partition u.t (u.n*u.n) (w j) (p j) from e j)

end Expansion

end GIE.Lift
