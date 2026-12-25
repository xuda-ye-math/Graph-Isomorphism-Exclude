module

public import GIE.Closure.Formula

@[expose] public section

/-! # Charging refinement, splitting and extraction of the final mask -/

noncomputable section
namespace GIE.Closure

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GIE.Arrays

variable {c : ∀ i, Fin (n i) → Bits} {A : ∀ i, Fin (n i) → Prop}
  {L : ∀ i, Fin (n i) → Fin (n i) → Bits} {P : ∀ i, Relation (Fin (n i))}

theorem refine_board (hn : Num Γ n) (hp : Board Γ P) (hl : Grid Γ L)
    (he : ∀ i, Equivalence (P i)) :
    Board Γ (fun i => refine (L i) (P i)) := by
  apply Board.make hn hn
  have s := (hn.liftFin n).liftFin (next n)
  have p := (hp.lift n).lift (next n)
  let x := fun z : Pos (next n) => z.1.2
  have t := balance_test (x := x) (y := Sigma.snd) s p ((hl.lift n).lift (next n))
    (fun z => he z.1.1) (ix Γ n) (iy Γ n)
  exact (p.get (x := x) (y := Sigma.snd) (ix Γ n) (iy Γ n)).both t

theorem size_board {x : ∀ i, Fin (n i)} (hp : Board Γ P) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => amount (P i (x i))) :=
  Mask.count (a := fun i => P i (x i)) (Grid.row hp (x := x) hx)

theorem split_board (hn : Num Γ n) (hp : Board Γ P) (ht : Num Γ m) :
    Board Γ (fun i => split (m i) (P i)) := by
  apply Board.make hn hn
  have p := (hp.lift n).lift (next n)
  let x := fun z : Pos (next n) => z.1.2
  have s := Truth.less ((ht.liftFin n).liftFin (next n))
    (size_board (x := x) p (ix Γ n))
  have t := Truth.same (x := x) (y := Sigma.snd) (ix Γ n) (iy Γ n)
  exact (p.get (x := x) (y := Sigma.snd) (ix Γ n) (iy Γ n)).both (t.either s)

theorem singletons (hn : Num Γ n) (hp : Board Γ P) : Mask Γ (fun i => point (P i)) := by
  apply Mask.make hn
  apply Truth.all (hn.liftFin n) (F := fun z : Pos n => fun y => P z.1 z.2 y → z.2 = y)
  have p := (hp.lift n).lift (next n)
  let x := fun z : Pos (next n) => z.1.2
  exact (p.get (x := x) (y := Sigma.snd) (ix Γ n) (iy Γ n)).imp
    (Truth.same (x := x) (y := Sigma.snd) (ix Γ n) (iy Γ n))

theorem execute {d : α → ℕ} (hn : Num Γ n) (hd : Num Γ d) (ht : Num Γ m)
    (hc : View Γ c) (hl : Grid Γ L) (ha : Mask Γ A) :
    Board Γ (fun i => rounds (step (L i) (m i)) (start (c i) (A i)) (d i)) := by
  let Q i := rounds (step (L i) (m i)) (start (c i) (A i))
  let v i j := board (Q i j)
  refine Word.iterateFin (v := v) (begin_board hn hc ha) hd ?_
    (extent_num hn (extent_num hn (.const _ 2))) (fun i j _ => Board.size _)
  let x := fun z : Pos d => v z.1 z.2.val
  let Δ := (Γ.bindFin d).adjoin x
  have w : Board Δ (fun z => Q z.1 z.2.val) := Word.input Δ none
  have hs : Num Δ (fun z => n z.1) := Word.pull (hn.liftFin d).ones id some (fun _ _ => rfl)
  have b : Num Δ (fun z => m z.1) := Word.pull (ht.liftFin d).ones id some (fun _ _ => rfl)
  exact split_board hs (refine_board hs w ((hl.lift d).adjoin x)
    (fun _ => valid _ _ _ _ _)) b

theorem compute (hn : Num Γ n) (ht : Num Γ m) (hc : View Γ c)
    (hl : Grid Γ L) (ha : Mask Γ A) :
    Mask Γ (fun i => cl (c i) (L i) (m i) (A i)) :=
  singletons hn (execute (d := fun i => Nat.card (Fin (n i) × Fin (n i))) hn
    ((hn.mul hn).congr fun _ => by simp) ht hc hl ha)

end GIE.Closure
