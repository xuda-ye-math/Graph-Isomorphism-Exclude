module

public import GIE.Cores.Scenes

@[expose] public section

/-! # Every genuine core map occurs in a polynomial list of trials -/

noncomputable section
namespace GIE.Cores

open GI GIE.Pieces GIE.Boundary GIE.Closure GIE.Saturation Equiv

variable {n b t : ℕ} {A B : Piece n} {x y : Fin n} {p : Maps n}

open GIE.Lift GIE.Records

structure Test where
  n : ℕ
  b : ℕ
  t : ℕ
  bound : 5 ≤ t
  fits : b ≤ t
  A : Piece n
  B : Piece n

namespace Test

variable (u : Test) (R : CoprimeSolver)

def width := u.n*u.n

def start (j : Fin u.width) : Expansion where
  n := u.n
  t := u.t
  bound := u.bound
  A := initial u.t (prior u.A u.b u.t) j.divNat
  B := initial u.t (prior u.B u.b u.t) j.modNat
  seed := some (pairMap u.t j.divNat j.modNat)

def finish (j : Fin u.width) : Expansion where
  n := u.n
  t := u.t
  bound := u.bound
  A := whole u.t (prior u.A u.b u.t)
  B := whole u.t (prior u.B u.b u.t)
  seed := (u.start j).output R

def pools (j : Fin u.width) : Candidate.Pool u.n u.t := (u.finish R j).output R

theorem short (j : Fin u.width) : Candidate.short (u.pools R j) :=
  (u.finish R j).short R

theorem covers (hn : 0 < u.n) (hb : amount u.B.mark ≤ u.b)
    {p : Maps u.n} (h : u.A.Iso u.B p) :
    ∃ j, ∃ q ∈ Candidate.members (u.pools R j),
      ∀ x, (core u.B u.b u.t).core x → q x = p x := by
  let D := prior u.A u.b u.t
  let E := prior u.B u.b u.t
  have w : (cut D).Transport (cut E) p := prior_map h _ _
  obtain ⟨x,e⟩ := anchor (D := E) hn ((small_prior hb).trans u.fits)
  let j : Fin u.width := finProdFinEquiv (p x,x)
  have k : (j.divNat,j.modNat) = (p x,x) := finProdFinEquiv.symm_apply_apply _
  have s : (u.start j).A.Matches (u.start j).B p := by
    change (initial u.t D j.divNat).Matches (initial u.t E j.modNat) p
    rw [(Prod.mk.inj k).1,(Prod.mk.inj k).2]
    exact initial_moves w u.t x
  have seed : ∃ q ∈ Candidate.members (u.start j).seed,
      ∀ y, (u.start j).B.seed y → q y = p y := by
    change ∃ q ∈ Candidate.members (some (pairMap u.t j.divNat j.modNat)),
      ∀ y, y = j.modNat → q y = p y
    rw [(Prod.mk.inj k).1,(Prod.mk.inj k).2]
    exact starts _ x p
  obtain ⟨q,a,v⟩ := Expansion.complete (u := u.start j) R s seed
  have r (y : Fin u.n) (l : seeds u.t E y) : q y = p y := by
    apply v
    change cl (initial u.t E j.modNat).color (initial u.t E j.modNat).arc u.t
      (initial u.t E j.modNat).seed y
    rw [(Prod.mk.inj k).2]
    exact e y l
  obtain ⟨g,c,f⟩ := Expansion.complete (u := u.finish R j) (p := p) R
    (whole_moves w u.t) ⟨q,a,r⟩
  refine ⟨j,g,c,fun y l => f y ?_⟩
  change cl (whole u.t E).color (whole u.t E).arc u.t (whole u.t E).seed y
  rw [whole_cl]
  exact l.2

end Test

end GIE.Cores
