module

public import GIE.Restriction.Complement
public import GIE.Boundary.Project

@[expose] public section

/-! # Polynomial decoding of permutations supplied only on the seed slots -/

noncomputable section
namespace GIE.Restriction

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Lift GIE.Closure GIE.Boundary GIE.Wire
open scoped Classical

variable {α : Type} {Γ : Context α} {n : α → ℕ}

variable {A B : ∀ i, Mark (n i)} {p : ∀ i, Maps (n i)}

theorem complement (hn : Num Γ n) (a : Mask Γ A) :
    Mask Γ (fun i => outside (A i)) :=
  Mask.make hn (((a.lift n).get (x := Sigma.snd) (Num.finIndex Γ n)).neg)

theorem entry_test {x y : ∀ i, Fin (n i)} {v : ∀ i, Maps (amount (A i))}
    (hn : Num Γ n) (a : Mask Γ A) (b : Mask Γ B) (w : Scan.Table Γ v)
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val)) :
    Truth Γ (fun i => entry (A i) (B i) (v i) (x i) (y i)) := by
  let d i := amount (A i)
  have t := Num.finIndex Γ d
  have s := (w.liftFin d).apply (j := Sigma.snd) t
  apply Truth.either
  · apply Truth.any a.count (F := fun i j => slots (d i) (B i) (x i) j ∧
      slots (d i) (A i) (y i) (v i j))
    exact (((slots_board hn a.count b).lift d).get (x := fun z => x z.1)
      (y := Sigma.snd) (hx.liftFin d) t).both (((slots_board hn a.count a).lift d).get
        (x := fun z => y z.1) (y := fun z => v z.1 z.2) (hy.liftFin d) s)
  · exact (b.get (x := x) hx).neg.both ((a.get (x := y) hy).neg.both
      (Truth.num (before_num (x := y) hn (complement hn a) hy)
        (before_num (x := x) hn (complement hn b) hx)))

theorem expand (hn : Num Γ n) (a : Mask Γ A) (b : Mask Γ B)
    (r : ∀ i, Ordered (A i) (B i) (p i)) (w : Scan.Table Γ (fun i => small (r i))) :
    Scan.Table Γ p := by
  apply Scan.table hn
  let Q := fun z : Pos n => entry (A z.1) (B z.1) (small (r z.1)) z.2
  have yes : ∀ z, ∃ j, Q z j := fun z => ⟨_,(entry_iff (r z.1) _ _).mpr rfl⟩
  have h := entry_test (n := next (next n)) (x := fun z => z.1.2) (y := Sigma.snd)
    (A := fun z => A z.1.1) (B := fun z => B z.1.1) (v := fun z => small (r z.1.1))
    ((hn.liftFin n).liftFin (next n)) ((a.lift n).lift (next n)) ((b.lift n).lift (next n))
    ((w.liftFin n).liftFin (next n)) (ix Γ n) (iy Γ n)
  exact (first_num (Q := Q) yes (hn.liftFin n) h).congr fun z =>
    congrArg Fin.val ((entry_iff (r z.1) _ _).mp (first_hit (yes z))).symm

end GIE.Restriction
