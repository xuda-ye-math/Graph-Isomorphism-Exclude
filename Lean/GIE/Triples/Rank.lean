module

public import GIE.Saturation.Invariant

@[expose] public section

/-! # Joint three-dimensional refinement on the unmarked interior -/

noncomputable section
namespace GIE.Triples

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv
open GIE.Saturation (index rank_lt rank_eq index_le transfer)

variable {n : ℕ} {A B : Cut n} {p : Maps n}

abbrev Site (n : ℕ) := Fin n × Fin n × Fin n
abbrev Dye (n : ℕ) := Site n → ℕ

def width (n : ℕ) := n*(n*n)+1
def span (n : ℕ) := 7 + width n * (width n * width n)

/-- All three replacements use the very same interior vertex. -/
def freq (A : Cut n) (c : Dye n) (w : Site n) (a b d : ℕ) :=
  amount (fun z => A.rest z ∧ c (z,w.2.1,w.2.2) = a ∧
    c (w.1,z,w.2.2) = b ∧ c (w.1,w.2.1,z) = d)

/-- The first bit places every triple with a padding vertex last. The
six remaining bits describe the atomic type of an interior triple. -/
def initial (A : Cut n) (w : Site n) (i : ℕ) :=
  if i = 0 then bit (¬(A.rest w.1 ∧ A.rest w.2.1 ∧ A.rest w.2.2)) else
  if i = 1 then bit (w.1 = w.2.1) else
  if i = 2 then bit (w.1 = w.2.2) else
  if i = 3 then bit (w.2.1 = w.2.2) else
  if i = 4 then bit (A.edge w.1 w.2.1) else
  if i = 5 then bit (A.edge w.1 w.2.2) else bit (A.edge w.2.1 w.2.2)

/-- Among lists of equal length, more copies at the first differing
entry put the sorted list first. The last six coordinates are constant
zero-frequency bins. Tied names use the position of their first copy. -/
def key (A : Cut n) (j : ℕ) (c : Dye n) (w : Site n) (i : ℕ) :=
  if j = 0 then initial A w i else
  if i = 0 then c w else
    n - freq A c w ((i-1) / (width n * width n))
      (((i-1) / width n) % width n) ((i-1) % width n)

def profile (A : Cut n) (j : ℕ) (c : Dye n) (w : Site n) : Lex (Fin (span n) → ℕ) :=
  toLex fun i => key A j c w i.val

def refineAt (A : Cut n) (j : ℕ) (c : Dye n) : Dye n := index (profile A j c)

def start (A : Cut n) := refineAt A 0 (fun _ => 0)
def step (A : Cut n) := refineAt A 1
def depth (n : ℕ) := Nat.card (Site n × Site n)
def series (A : Cut n) := rounds (step A) (start A)
def stable (A : Cut n) := series A (depth n)
def pairColor (A : Cut n) (x y : Fin n) := stable A (x,y,y)
def dial (A : Cut n) (x : Fin n) := pairColor A x x

theorem bound (A : Cut n) (j : ℕ) (c : Dye n) (w : Site n) :
    refineAt A j c w < width n := by
  apply Nat.lt_succ_of_le
  simpa [Site,refineAt] using index_le (profile A j c) w

end GIE.Triples
