module

public import GIE.Closure.Graphs
public import GIE.Arrays.Index

@[expose] public section

/-! # Computing the finite histogram tests from explicit tables -/

noncomputable section
namespace GIE.Closure

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GIE.Arrays

variable {c : ∀ i, Fin (n i) → Bits} {A : ∀ i, Fin (n i) → Prop}
  {L : ∀ i, Fin (n i) → Fin (n i) → Bits} {P : ∀ i, Relation (Fin (n i))}

theorem begin_board (hn : Num Γ n) (hc : View Γ c) (ha : Mask Γ A) :
    Board Γ (fun i => start (c i) (A i)) := by
  apply Board.make hn hn
  have u := (hc.lift n).lift (next n)
  have a := (ha.lift n).lift (next n)
  let x := fun z : Pos (next n) => z.1.2
  let y := fun z : Pos (next n) => z.2
  exact (Truth.eq (u.get (j := x) (ix Γ n)) (u.get (j := y) (iy Γ n))).both
    ((Truth.same (x := x) (y := y) (ix Γ n) (iy Γ n)).either
      (((a.get (x := x) (ix Γ n)).neg).both ((a.get (x := y) (iy Γ n)).neg)))

theorem compute_mass {x y : ∀ i, Fin (n i)} {d : α → Bits}
    (hn : Num Γ n) (hp : Board Γ P) (hl : Grid Γ L)
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) (hd : Word Γ d) :
    Num Γ (fun i => mass (P i) (L i) (x i) (y i) (d i)) := by
  apply Truth.count hn (F := fun i z => P i (y i) z ∧ L i (x i) z = d i)
  have p := (hp.lift n).get (x := fun z => y z.1) (y := Sigma.snd)
    (hy.liftFin n) (Num.finIndex Γ n)
  have v := (hl.lift n).get (x := fun z => x z.1) (y := Sigma.snd)
    (hx.liftFin n) (Num.finIndex Γ n)
  exact p.both (Truth.eq v (hd.liftFin n))

theorem balance_test {x y : ∀ i, Fin (n i)} (hn : Num Γ n) (hp : Board Γ P) (hl : Grid Γ L)
    (he : ∀ i, Equivalence (P i)) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) : Truth Γ (fun i => balanced (L i) (P i) (x i) (y i)) := by
  have s := (hn.liftFin n).liftFin (next n)
  have p := (hp.lift n).lift (next n)
  have l := (hl.lift n).lift (next n)
  have d := l.get (x := fun z => z.1.2) (y := Sigma.snd) (ix Γ n) (iy Γ n)
  have a := compute_mass (x := fun z : Pos (next n) => x z.1.1) (y := Sigma.snd) s p l
    ((hx.liftFin n).liftFin (next n)) (iy Γ n) d
  have b := compute_mass (x := fun z : Pos (next n) => y z.1.1) (y := Sigma.snd) s p l
    ((hy.liftFin n).liftFin (next n)) (iy Γ n) d
  exact (Truth.all₂ hn (P := fun i u v =>
    mass (P i) (L i) (x i) v (L i u v) = mass (P i) (L i) (y i) v (L i u v))
      (Truth.num a b)).iff fun i => (histogram (he i) (x i) (y i)).symm

end GIE.Closure
