module

public import GIMachine.First.Atom.Probe.Tables
public import GITheory.Table.ColorSwaps

@[expose] public section

/-!
# The complete ordered swap list

The ambient action is the symmetric group. Its generator stream scans
both endpoints in order, including the diagonal. A swapped table is
formed by two equality tests at each point.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.ShortDomain

open Formula Image

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem swap (i j : ∀ a, Fin (n a)) (hn : Num Γ n)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Scan.Table Γ (fun a => Equiv.swap (i a) (j a)) := by
  let k := Num.finIndex Γ n
  apply Scan.table hn
  apply (k.iteEq (hi.liftFin n) (hj.liftFin n)
    (k.iteEq (hj.liftFin n) (hi.liftFin n) k)).congr
  intro z
  simp only [Equiv.swap_apply_def,Fin.val_inj]
  split_ifs <;> rfl

theorem rangeLength (hn : Num Γ n) : Num Γ (fun a => (List.finRange (n a)).length) :=
  hn.congr fun _ => List.length_finRange.symm

theorem index (Γ : Context α) (n : α → ℕ) :
    Num (Γ.bindFin (fun a => (List.finRange (n a)).length))
      (fun z => ((List.finRange (n z.1)).get z.2).val) := by
  apply (Num.finIndex Γ (fun a => (List.finRange (n a)).length)).congr
  intro z
  simp

theorem row (i : ∀ a, Fin (n a)) (hn : Num Γ n) (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => (List.finRange (n a)).map (Equiv.swap (i a))) := by
  let l := fun a => List.finRange (n a)
  let k := fun a => (l a).length
  have hw := swap (Γ := Γ.bindFin k) (n := fun z => n z.1) (fun z => i z.1)
    (fun z => (l z.1).get z.2) (hn.liftFin k) (hi.liftFin k) (index Γ n)
  exact Atom.Probe.mapTables (n := n) (l := l) (fun a => Equiv.swap (i a)) (rangeLength hn) hw

theorem swaps (hn : Num Γ n) : PermList Γ (fun a => GI.Tables.swaps (n a)) := by
  let l := fun a => List.finRange (n a)
  let k := fun a => (l a).length
  have hw := row (Γ := Γ.bindFin k) (n := fun z => n z.1) (fun z => (l z.1).get z.2)
    (hn.liftFin k) (index Γ n)
  exact Atom.Probe.collect (n := n) (l := l) (fun a i => (l a).map (Equiv.swap i))
    (rangeLength hn) hw

end GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
