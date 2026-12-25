module

public import GIMachine.First.Direct.Mask.Majority
public import GIMachine.First.Wreath.Ambient

@[expose] public section

/-!
# Searching the cycle list

A candidate has to agree with the prescribed permutation on every
natural letter and pass a second test on its lifted row action. There
may be repeated lifts. An existential search avoids choosing among them.
-/

noncomputable section

namespace GI.RAM.First.Direct.Mask

open Formula Image
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {v n : α → ℕ}

theorem equal {x y : ∀ a, Fin (v a)} (hx : Num Γ (fun a => (x a).val))
    (hy : Num Γ (fun a => (y a).val)) :
    Num Γ (fun a => bit (x a = y a)) := by
  apply (hx.iteEq hy (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  simp [bit, Fin.val_inj]

theorem swap {x y : ∀ a, Fin (v a)} (hv : Num Γ v)
    (hx : Num Γ (fun a => (x a).val)) (hy : Num Γ (fun a => (y a).val)) :
    Scan.Table Γ (fun a => Equiv.swap (x a) (y a)) := by
  apply Scan.table hv
  exact (Blocks.swap_num (hx.liftFin v) (hy.liftFin v) (Num.finIndex Γ v)).congr
    (fun _ => Blocks.swap_eq _ _ _)

theorem search (hv : Num Γ v) (hn : Num Γ n)
    (t : ∀ a, Fin (n a) → Perm (v a)) (p : ∀ a, Fin (n a) → Prop)
    (ht : Scan.Table (Γ.bindFin n) (fun z => t z.1 z.2))
    (hp : Num (Γ.bindFin n) (fun z => bit (p z.1 z.2)))
    (x y z : ∀ a, Fin (v a))
    (hx : Num Γ (fun a => (x a).val)) (hy : Num Γ (fun a => (y a).val))
    (hz : Num Γ (fun a => (z a).val)) :
    Num Γ (fun a => bit (x a ≠ y a ∧ x a ≠ z a ∧ y a ≠ z a ∧
      ∃ i, t a i = Equiv.swap (x a) (y a) * Equiv.swap (x a) (z a) ∧ p a i)) := by
  let target := fun a => Equiv.swap (x a) (y a) * Equiv.swap (x a) (z a)
  have table : Scan.Table Γ target :=
    (swap (x := x) (y := y) hv hx hy).mul (swap (x := x) (y := z) hv hx hz) hv
  have hit : Num (Γ.bindFin n) (fun b => bit (t b.1 b.2 = target b.1)) :=
    (bit_isZero (ht.distance_num (table.liftFin n) (hv.liftFin n))).congr
      (fun _ => by rw [Scan.distance_eq])
  have miss := noneFin hn (p := fun a i => t a i = target a ∧ p a i) (bit_and hit hp)
  have find : Num Γ (fun a => bit (∃ i, t a i = target a ∧ p a i)) :=
    (bit_not miss).congr (fun _ => by simp)
  exact bit_and (bit_not (equal (x := x) (y := y) hx hy))
    (bit_and (bit_not (equal (x := x) (y := z) hx hz))
      (bit_and (bit_not (equal (x := y) (y := z) hy hz)) find))

end GI.RAM.First.Direct.Mask
