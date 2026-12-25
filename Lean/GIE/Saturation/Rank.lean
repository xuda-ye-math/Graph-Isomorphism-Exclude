module

public import GIE.Pieces.Inputs
public import Mathlib.Order.PiLex

@[expose] public section

/-! # Canonical ranks, with all tied pairs receiving the same name -/

noncomputable section
namespace GIE.Saturation

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv

variable {n t : ℕ} {A B : Cut n} {x y z u v : Fin n} {p : Maps n}

section
variable {U V X : Type} [Finite U] [LinearOrder X] {r : U → X} {a c : U}

def index (r : U → X) (a : U) := amount (fun b => r b < r a)

theorem index_le (r : U → X) (a : U) : index r a ≤ Nat.card U := Finite.card_subtype_le _

theorem increasing (h : r a < r c) : index r a < index r c :=
  strict (fun _ t => lt_trans t h) (w := a) h (lt_irrefl _)

theorem rank_eq : index r a = index r c ↔ r a = r c := by
  refine ⟨fun h => le_antisymm (not_lt.mp (fun e => (increasing e).ne h.symm))
    (not_lt.mp (fun e => (increasing e).ne h)),?_⟩
  intro e
  rw [index,index,e]

theorem rank_lt : index r a < index r c ↔ r a < r c := by
  refine ⟨fun h => ?_,increasing⟩
  exact lt_of_not_ge fun l => l.eq_or_lt.elim
    (fun e => h.ne (rank_eq.mpr e.symm)) (fun e => h.not_ge (increasing e).le)

omit [Finite U] in
theorem transfer {s : V → X} (e : U ≃ V) (h : ∀ a, r a = s (e a)) (a : U) :
    index r a = index s (e a) := through e (fun _ => by rw [h,h])

end

abbrev Palette (n : ℕ) := Fin n → Fin n → ℕ
abbrev Sites (n : ℕ) := Fin n × Fin n

def width (n : ℕ) := n*n+1
def span (n : ℕ) := 9 + width n * width n

def dial (c : Palette n) (x : Fin n) := c x x

def group (A : Cut n) (c : Palette n) (x : Fin n) := (A.core x,A.rest x,dial c x)

def reach (A : Cut n) (t : ℕ) (c : Palette n) (x : Fin n) :=
  cl (group A c) c t (fun y => y = x)

def freq (c : Palette n) (x y : Fin n) (a b : ℕ) :=
  amount (fun z => c x z = a ∧ c z y = b)

def key (A : Cut n) (t : ℕ) (c : Palette n) (x y : Fin n) (i : ℕ) :=
  if i = 0 then c x y else
  if i = 1 then c y x else
  if i = 2 then dial c x else
  if i = 3 then dial c y else
  if i = 4 then bit (x = y) else
  if i = 5 then bit (A.edge x y) else
  if i = 6 then bit (A.core x) else
  if i = 7 then bit (A.rest x) else
  if i = 8 then bit (reach A t c x y) else
    freq c x y ((i-9) / width n) ((i-9) % width n)

def profile (A : Cut n) (t : ℕ) (c : Palette n) (w : Sites n) : Lex (Fin (span n) → ℕ) :=
  toLex fun i => key A t c w.1 w.2 i.val

def next (A : Cut n) (t : ℕ) (c : Palette n) : Palette n :=
  fun x y => index (profile A t c) (x,y)

def bounded (c : Palette n) := ∀ x y, c x y < width n

theorem next_bound (A : Cut n) (t : ℕ) (c : Palette n) : bounded (next A t c) := by
  intro x y
  apply Nat.lt_succ_of_le
  simpa [Sites,next] using index_le (profile A t c) (x,y)

end GIE.Saturation
