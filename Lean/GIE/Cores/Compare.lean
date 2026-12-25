module

public import GIE.Cores.Launch

@[expose] public section

/-! # A complete bottom-up step for a pair of pieces -/

noncomputable section
namespace GIE.Cores

open GI GIE.Pieces GIE.Boundary GIE.Closure GIE.Saturation Equiv

variable {n b t : ℕ} {A B : Piece n} {x y : Fin n} {p : Maps n}

open GIE.Lists GIE.Records GI.FiniteAlgebra.Transport

structure Small (b t : ℕ) (A : Piece n) : Prop where
  mark : amount A.mark ≤ b
  rim : ∀ i, amount ((core A b t).rim i) ≤ b

structure Compare extends Test where
  pos : 0 < n
  m : ℕ
  left : (core A b t).Directory m
  right : (core B b t).Directory m
  a : Small b t A
  c : Small b t B
  T : Index m b
  law : T.Law
  readyA : left.Ready T
  readyB : right.Ready T
  data : left.Contains right T

namespace Compare

variable (u : Compare) (L : Labels.Port) (R : CoprimeSolver) {l : ℕ} (S : Backend.Tables l)

def query : Query where
  n := u.n
  b := u.b
  t := u.t
  m := u.m
  bound := u.bound
  fits := u.fits
  A := core u.A u.b u.t
  B := core u.B u.b u.t
  left := u.left
  right := u.right
  T := u.T
  law := u.law
  liveA := u.readyA
  liveB := u.readyB
  correct := u.data
  width := u.a.mark
  smallA := u.a.rim
  smallB := u.c.rim

theorem cover : u.query.Covers (u.pools R) :=
  fun _ h => ⟨(core_map (A := u.A) (B := u.B) h u.b u.t).core,
    u.toTest.covers R u.pos u.c.mark h⟩

def answer := u.query.answer L R S (u.pools R)

theorem short : Short (u.answer L R S) := u.query.short L R S _

theorem exact : answers (u.answer L R S) = u.A.maps u.B u.b :=
  u.query.exact L R S _ (u.cover R)

end Compare

end GIE.Cores
