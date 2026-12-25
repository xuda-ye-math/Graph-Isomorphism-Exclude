module

public import GIE.Arrays.Predicates

@[expose] public section

/-! # Rectangular tables and predicate matrices -/

noncomputable section
namespace GIE.Arrays

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

def grid {r s : ℕ} (a : Fin r → Fin s → Bits) := code (fun i => code (a i))

def Grid (Γ : Context α) {n m : α → ℕ} (a : ∀ i, Fin (n i) → Fin (m i) → Bits) :=
  View Γ (fun i j => code (a i j))

namespace Grid

variable {a : ∀ i, Fin (n i) → Fin (m i) → Bits}

theorem lift (h : Grid Γ a) (d : α → ℕ) :
    Grid (Γ.bindFin d) (fun z => a z.1) := View.lift h d

theorem adjoin (h : Grid Γ a) (x : α → Bits) : Grid (Γ.adjoin x) a :=
  View.adjoin h x

theorem row (h : Grid Γ a) {x : ∀ i, Fin (n i)} (hx : Num Γ (fun i => (x i).val)) :
    View Γ (fun i => a i (x i)) := View.get h (j := x) hx

theorem get (h : Grid Γ a) {x : ∀ i, Fin (n i)} {y : ∀ i, Fin (m i)}
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) :
    Word Γ (fun i => a i (x i) (y i)) := (h.row (x := x) hx).get (j := y) hy

theorem make (hn : Num Γ n) (hm : Num Γ m)
    (h : Word ((Γ.bindFin n).bindFin (fun z => m z.1))
      (fun z => a z.1.1 z.1.2 z.2)) : Grid Γ a :=
  View.make hn (View.make (Γ := Γ.bindFin n) (n := fun z => m z.1) (a := fun z => a z.1 z.2) (hm.liftFin n) h)

theorem bound {r s b : ℕ} {x : Fin r → Fin s → Bits}
    (h : ∀ i j, (x i j).length ≤ b) :
    (grid x).length ≤ extent r (extent s b) :=
  size (fun i => size (h i))

end Grid

def board {r s : ℕ} (a : Fin r → Fin s → Prop) := grid (fun i j => binary (a i j))

def Board (Γ : Context α) {n m : α → ℕ} (a : ∀ i, Fin (n i) → Fin (m i) → Prop) :=
  Grid Γ (fun i j k => binary (a i j k))

namespace Board

variable {a : ∀ i, Fin (n i) → Fin (m i) → Prop}

theorem lift (h : Board Γ a) (d : α → ℕ) :
    Board (Γ.bindFin d) (fun z => a z.1) := Grid.lift h d

theorem adjoin (h : Board Γ a) (x : α → Bits) : Board (Γ.adjoin x) a :=
  Grid.adjoin h x

theorem get (h : Board Γ a) {x : ∀ i, Fin (n i)} {y : ∀ i, Fin (m i)}
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) :
    Truth Γ (fun i => a i (x i) (y i)) := Truth.read (Grid.get h (x := x) (y := y) hx hy)

theorem make (hn : Num Γ n) (hm : Num Γ m)
    (h : Truth ((Γ.bindFin n).bindFin (fun z => m z.1))
      (fun z => a z.1.1 z.1.2 z.2)) : Board Γ a := Grid.make hn hm h.write

theorem size {r s : ℕ} (x : Fin r → Fin s → Prop) :
    (board x).length ≤ extent r (extent s 2) :=
  Grid.bound fun _ _ => binary_size _

end Board

end GIE.Arrays
