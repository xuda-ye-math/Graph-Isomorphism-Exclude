module

public import GIE.Search.Read

@[expose] public section

/-! # The charged oracle for a whole system of prescribed images -/

noncomputable section
namespace GIE.Search

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Pieces GIE.Cores

open GIE.Lists GIE.Trees

variable {u : α → Room} {P : ∀ i, Pins (u i).n}
variable (L : Port) (R : CoprimeSolver) {l c : ℕ} (S : Backend.Tables l)

structure Ask where
  room : Room
  pins : Pins room.n

namespace Ask

def input (a : Ask) := pair a.room.word (board a.pins)

def probe (a : Ask) := trial a.room a.pins

def yes (a : Ask) := hit a.room a.pins

def size (a : Ask) := a.room.n

theorem parse {f : α → Ask} (w : Word Γ (fun i => (f i).input)) :
    Known Γ (fun i => (f i).room) ∧ Board Γ (fun i => (f i).pins) :=
  ⟨read (readPair w).1,(readPair w).2⟩

theorem send : Transform input (fun a => a.probe.input) :=
  fun f w => (parse (f := f) w).1.trial_word (parse (f := f) w).2

theorem order : Count input size := fun f w => (parse (f := f) w).1.size

variable (D : Schedule L)

theorem check (hr : SubsetProgram 20 R) :
    Routine c (fun a => Tables.fuel L R S D a.probe) input (fun a => binary a.yes) := by
  have h := ((Tables.table (c := c+1) L R S D hr).pull probe).pre send
  refine (h.call (z := input) input (fun _ w => w) (fun _ w => w)).post ?_
  intro α Γ f w
  obtain ⟨v,y⟩ := readPair w
  have e := Round.read (f := fun i => (f i).probe) (send f v)
  have t := Tables.read_final (a := fun i => Tables.final L R S (f i).probe) e y
  exact (t.iff fun i => tested _ _).write

end Ask

theorem pin_known {x : ∀ i, Fin (n i)} {A : ∀ i, Pins (n i)}
    (hn : Num Γ n) (p : Board Γ A) (hk : Num Γ k) (a : Num Γ (fun i => (x i).val)) :
    Board Γ (fun i => pin (A i) (k i) (x i)) := by
  apply Board.make hn hn
  apply Truth.either
  · exact ((p.lift n).lift (next n)).get (x := fun z => z.1.2) (y := Sigma.snd)
      (ix Γ n) (iy Γ n)
  · exact (Truth.num (ix Γ n) ((hk.liftFin n).liftFin _)).both
      (Truth.same (n := next (next n)) (x := Sigma.snd) (y := fun z => x z.1.1)
        (iy Γ n) ((a.liftFin n).liftFin _))

theorem choose_num {j : α → ℕ}
    (h : Known Γ u) (a : Mask Γ (fun i => test (u i) (P i) (j i))) :
    Num Γ (fun i => (choose (u i) (P i) (j i)).val) := by
  let n i := (u i).n
  have r := (a.lift n).get (x := Sigma.snd) (Num.finIndex Γ n)
  exact first_num (Q := fun i => available (u i) (P i) (j i)) (fun _ => some_choice ..)
    h.size (r.either ((Truth.any (F := fun i => test (u i) (P i) (j i)) h.size r).neg.lift n))

end GIE.Search
