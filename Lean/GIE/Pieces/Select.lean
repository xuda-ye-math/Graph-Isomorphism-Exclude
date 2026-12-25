module

public import GIE.Pieces.Names

@[expose] public section

/-! # Reading all occurrences of a boundary in the pooled table -/

noncomputable section
namespace GIE.Pieces.Cut.Known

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

variable {A : ∀ i, Cut (n i)} {x y : ∀ i, Fin (n i)}

variable {d : ∀ i, Directory (A i) (m i)}

abbrev Names (Γ : Context α) {m n : α → ℕ} {A : ∀ i, Cut (n i)}
    (d : ∀ i, Directory (A i) (m i)) :=
  View Γ (fun i x => Codec.nat.put ((d i).name x).val)

theorem select {j : ∀ i, Fin (m i)} (a : Known Γ A) (s : Names Γ d)
    (hx : Num Γ (fun i => (x i).val)) (hj : Num Γ (fun i => (j i).val)) :
    Truth Γ (fun i => (d i).select (x i) (j i)) := by
  apply (a.first (x := x) hx).both
  apply Truth.any a.order (F := fun i y => ((A i).first y ∧ (A i).rim y = (A i).rim (x i)) ∧
    (d i).name y = j i)
  have h := a.lift n
  have f := Num.finIndex Γ n
  have g := h.first (n := next n) (x := Sigma.snd) f
  have r := h.same_rim (n := next n) (x := Sigma.snd) (y := fun z => x z.1) f (hx.liftFin n)
  have t := (s.lift n).get (j := Sigma.snd) f
  have w : Num (Γ.bindFin n) (fun z => ((d z.1).name z.2).val) :=
    t.headField.congr fun z => by simpa using field_zero ((d z.1).name z.2).val []
  exact (g.both r).both (Truth.same (n := fun z : Pos n => m z.1)
    (x := fun z => (d z.1).name z.2) (y := fun z => j z.1) w (hj.liftFin n))

theorem all (a : Known Γ A) (s : Names Γ d) (hm : Num Γ m) :
    Board Γ (fun i => (d i).select) := by
  apply Board.make a.order hm
  let k := fun z : Pos n => m z.1
  exact ((a.lift n).lift k).select (n := fun z => n z.1.1) (m := next k)
    (j := Sigma.snd) (x := fun z => z.1.2) (d := fun z => d z.1.1)
    ((s.lift n).lift k) ((Num.finIndex Γ n).liftFin k) (Num.finIndex _ k)

end GIE.Pieces.Cut.Known
