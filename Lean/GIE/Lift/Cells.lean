module

public import GIE.Lift.Stage

@[expose] public section

/-! # Writing a binary matrix in the product action -/

noncomputable section
namespace GIE.Lift

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Occurrences GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}

open GIE.Closure

theorem stamp_word {P : ∀ i, Fin (k i) → Fin (n i) → Prop}
    (hn : Num Γ n) (hk : Num Γ k) (hp : Board Γ P) :
    SetWord Γ (fun i => stamp (P i)) := by
  let s i := k i*n i
  apply SetWord.make (hk.mul hn)
  obtain ⟨a,b⟩ := digits (m := fun z => k z.1) (j := Sigma.snd)
    (hn.liftFin s) (Num.finIndex Γ s)
  exact ((hp.lift s).get (x := fun z => z.2.divNat) (y := fun z => z.2.modNat) a b).iff
    fun _ => by simp [stamp]

namespace Scene

def code {v : ℕ} (A : Scene v) := pair (Arrays.code A.color) (pair (mask A.seed) (grid A.arc))

structure Visible (Γ : Context α) {n : α → ℕ} (A : ∀ i, Scene (n i)) : Prop where
  color : View Γ (fun i => (A i).color)
  seed : Mask Γ (fun i => (A i).seed)
  arc : Grid Γ (fun i => (A i).arc)

variable {A : ∀ i, Scene (n i)}

theorem visible (h : Word Γ (fun i => (A i).code)) : Visible Γ A :=
  ⟨(readPair h).1,(readPair (readPair h).2).1,(readPair (readPair h).2).2⟩

theorem Visible.write (h : Visible Γ A) : Word Γ (fun i => (A i).code) :=
  writePair h.color (writePair h.seed h.arc)

theorem first_cell {x : ∀ i, Fin (n i)} (hn : Num Γ n) (s : Mask Γ (fun i => (A i).seed))
    (hx : Num Γ (fun i => (x i).val)) :
    SetWord Γ (fun i => ((A i).mark (x i)).1) := by
  let u := fun _ : α => 1
  apply stamp_word (P := fun i _ y => (A i).seed (x i) ∧ x i = y) hn (Num.const Γ 1)
  apply Board.make (Num.const Γ 1) hn
  let d := fun z : Pos u => n z.1
  exact (((s.get (x := x) hx).lift u).lift d).both (Truth.same
    (x := fun z : Pos d => x z.1.1) (y := Sigma.snd) ((hx.liftFin u).liftFin d)
    (Num.finIndex _ d))

theorem Visible.marks (a : Visible Γ A) (hn : Num Γ n) :
    Given Γ (fun i => (A i).mark) := by
  apply View.make (a := fun i j => labelWord ((A i).mark j)) hn
  have x := Num.finIndex Γ n
  have y := first_cell (n := next n) (A := fun z => A z.1) (x := Sigma.snd) (hn.liftFin n) (a.seed.lift n) x
  have c := (a.color.lift n).get (j := Sigma.snd) x
  exact writePair y c

end Scene

end GIE.Lift
