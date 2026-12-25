module

public import GIE.Selection.Witness

@[expose] public section

/-! # One fixed source witness and every possible image -/

noncomputable section
namespace GIE.Selection

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv
open GIE.Arrays GIE.Lift GIE.Anchors
open scoped Classical

variable {n b t k : ℕ} {A B : Piece n} {p : Maps n} {x y : Fin n}

open GIE.Records

structure Request extends Cores.Test where
  k : ℕ

namespace Request
variable (u : Request) (R : CoprimeSolver)

abbrev size := Anchors.span u.n u.k
abbrev width := u.size

def start (j : Fin u.width) : Expansion where
  n := u.n
  t := u.t
  bound := u.bound
  A := initial u.A j
  B := initial u.B (witness u.B u.t u.k)
  seed := some (unitSeed u.n u.t)

def finish (j : Fin u.width) : Expansion where
  n := u.n
  t := u.t
  bound := u.bound
  A := whole u.A u.t u.k
  B := whole u.B u.t u.k
  seed := (u.start j).output R

def pools (j : Fin u.width) : Candidate.Pool u.n u.t := (u.finish R j).output R

theorem covers (hb : amount u.B.mark ≤ u.b) {p : Maps u.n} (h : u.A.Iso u.B p) :
    ∃ j, ∃ q ∈ Candidate.members (u.pools R j),
      ∀ x, (core u.B u.t u.k).core x → q x = p x := by
  let a := witness u.B u.t u.k
  have w := witness_covers (A := u.B) (hb.trans u.fits) u.k
  let j : Fin u.width := move p a
  have s : (u.start j).A.Matches (u.start j).B p := by
    exact initial_moves h a
  have l : (u.start j).Allowed p :=
    ⟨_,mem_rightSet_self _ (unitSeed u.n u.t).z.rep,fun _ e => False.elim e⟩
  obtain ⟨q,f,v⟩ := Expansion.complete (u := u.start j) R s l
  have r (y : Fin u.n) (e : seeds u.B u.t u.k y) : q y = p y := by
    apply v
    exact w y e
  obtain ⟨g,c,m⟩ := Expansion.complete (u := u.finish R j) (p := p) R
    (whole_moves h u.t u.k) ⟨q,f,r⟩
  exact ⟨j,g,c,fun y e => m y (domain_covers u.B u.t u.k y e)⟩

end Request

end GIE.Selection
