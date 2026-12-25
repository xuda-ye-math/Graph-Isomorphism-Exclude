module

public import GIE.Tables.Base

@[expose] public section

/-! # A decreasing depth with one fixed-size table of cosets -/

noncomputable section
namespace GIE.Tables

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Lists

variable {u : Round} {d : ℕ}

variable (L : Labels.Port) (R : CoprimeSolver) {l : ℕ} (S : Backend.Tables l)

def Solved.redepth {e : ℕ} (a : Solved u d) (h : d = e) : Solved u e where
  data := a.data
  exact i j := by rw [← h]; exact a.exact i j
  short := a.short

def trace (u : Round) : (j : ℕ) → Solved u (u.n-j)
  | 0 => .base u
  | j+1 =>
    if h : j < u.n then
      ((trace u j).redepth (show u.n-j = u.n-(j+1)+1 by omega)).up L R S (by omega)
    else (trace u j).redepth (by omega)

abbrev Phase := Machine.Positions (fun u : Round => u.n)

def depth (z : Phase) := z.1.n - (z.2.val+1)

def later (z : Phase) : Solved z.1 (depth z+1) :=
  (trace L R S z.1 z.2.val).redepth (by have v : z.2.val < z.1.n := z.2.isLt; unfold depth; omega)

def job (z : Phase) (i j : Key z.1) :=
  (later L R S z).compare (show depth z < z.1.n by have v : z.2.val < z.1.n := z.2.isLt; unfold depth; omega) i j

theorem next_data (z : Phase) (i j : Key z.1) :
    (trace L R S z.1 (z.2.val+1)).data i j = (job L R S z i j).answer L R S := by
  rw [trace,dite_eq_left z.2.isLt]
  rfl

def final (u : Round) : Solved u 0 := (trace L R S u u.n).redepth (Nat.sub_self _)

end GIE.Tables
