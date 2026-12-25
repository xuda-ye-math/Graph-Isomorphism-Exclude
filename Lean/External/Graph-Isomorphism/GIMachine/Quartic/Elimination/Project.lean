module

public import GIMachine.Quartic.Elimination.Pivot
public import GIMachine.Quartic.Elimination.Frame
public import GIMachine.Quartic.Field.Inverse

@[expose] public section

/-!
# Applying one pivot to arbitrary linear observations

A single pivot index controls every table. The multiplier is read from
the equation probes. The row subtraction can then be performed on any
other linear observations independently, without solving for a basis.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {cs ds : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))} {xs ys : ∀ a, List (V a)}

theorem scale_row {x : ∀ a, V a} {k : ∀ a, ZMod (p a)}
    (hp : Num Γ p) (hk : Coeff Γ k) (hx : Word Γ (fun a => row (ds a) (x a))) :
    Word Γ (fun a => row (ds a) (k a • x a)) := by
  let n := fun a => (ds a).length
  apply write_row (width hx)
  apply ((hk.liftFin n).mul (all_values hx) (hp.liftFin n)).congr
  intro z
  rw [map_smul,smul_eq_mul]

theorem sub_row {x y : ∀ a, V a} (hp : Num Γ p)
    (hx : Word Γ (fun a => row (ds a) (x a))) (hy : Word Γ (fun a => row (ds a) (y a))) :
    Word Γ (fun a => row (ds a) (x a - y a)) := by
  apply write_row (width hx)
  apply ((all_values hx).sub (all_values hy) (hp.liftFin _)).congr
  intro z
  rw [map_sub]

theorem column (hc : Num Γ (fun a => (cs a).length))
    (hx : Word Γ (fun a => rows (cs a) (xs a)))
    {j : ∀ a, Fin (cs a).length} (hj : Num Γ (fun a => (j a).val)) :
    Coeff (Γ.bindFin fun a => (xs a).length)
      (fun z => (cs z.1).get (j z.1) ((xs z.1).get z.2)) := by
  let n := fun a => (xs a).length
  exact value_at (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (cs := fun z => cs z.1) (x := fun z => (xs z.1).get z.2)
    (j := fun z => j z.1) (all_rows hc hx) (hj.liftFin n)

theorem project (hp : Num Γ p) (hc : Num Γ (fun a => (cs a).length))
    (hd : Num Γ (fun a => (ds a).length)) (hx : Word Γ (fun a => rows (cs a) (xs a)))
    (hy : Word Γ (fun a => rows (ds a) (xs a)))
    {j : ∀ a, Fin (cs a).length} (hj : Num Γ (fun a => (j a).val))
    {i : ∀ a, Fin (xs a).length} (hi : Num Γ (fun a => (i a).val))
    (he : ∀ a, pivot (xs a) ((cs a).get (j a)) = some ((xs a).get (i a))) :
    Word Γ (fun a => rows (ds a) (projectRows ((cs a).get (j a)) (xs a))) := by
  let n := fun a => (xs a).length
  let f := fun a => (cs a).get (j a)
  let v := fun a => (xs a).get (i a)
  let y := fun a => (f a (v a))⁻¹ • v a
  let u := fun a x => x - f a x • y a
  have k := entry hc hx (i := i) (j := j) hi hj
  have base := scale_row hp (k.inv hp) (row_at hd hy (i := i) hi)
  have shift := scale_row (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (V := fun z => V z.1) (ds := fun z => ds z.1) (x := fun z => y z.1)
    (hp.liftFin n) (column hc hx (j := j) hj) (base.liftFin n)
  have out := sub_row (Γ := Γ.bindFin n) (p := fun z => p z.1)
    (V := fun z => V z.1) (ds := fun z => ds z.1)
    (hp.liftFin n) (all_rows hd hy) shift
  apply (map_rows (l := xs) (cs := ds) u (count hx) out).congr
  intro a
  have eq := he a
  unfold pivot at eq
  rw [projectRows,eq]

end GI.RAM.Quartic.Elimination
