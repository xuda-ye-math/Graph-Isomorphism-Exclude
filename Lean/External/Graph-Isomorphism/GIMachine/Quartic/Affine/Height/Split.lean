module

public import GIMachine.Quartic.Affine.Height.Fold
public import GIMachine.Quartic.Affine.Height.Lists
public import GIMachine.Quartic.Aligned.Common.Schedule.Iteration.Model
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Computing the parts of the final residual

The witness carries an ordered presentation of the last residual.
Its denominator must be compressed in the restricted domain. Each
of the three scheduled queries then starts from the prescribed base
and retains precisely the complementary projection kernels.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.Quartic.Aligned.Common.Schedule.Iteration

abbrev domain (x : Task) := x.v.restrict x.R.witness.group

abbrev bottom (x : Task) := x.R.low x.v.D x.k x.hk

abbrev factors (x : Task) :=
  simpleMaps (domain x).D x.R.roots x.R.roots_eq (bottom x)

variable {α : Type} {Γ : Context α}

theorem flag {l : α → Bool} (h : Num Γ (fun i => bit (l i = true))) (b : Bool) :
    Num Γ (fun i => bit (l i = b)) := by
  cases b with
  | true => exact h
  | false =>
    apply (bit_not h).congr
    intro i
    cases l i <;> simp

theorem excluded {l : α → Bool} (h : Num Γ (fun i => bit (l i = true))) (b : Option Bool) :
    Num Γ (fun i => bit (decide (some (l i) ≠ b) = true)) := by
  cases b with
  | none => exact (Num.const _ 1).congr fun _ => (bit_true (by simp)).symm
  | some b =>
    apply (bit_not (flag h b)).congr
    intro i
    simp

variable (x : α → Task) (hn : Num Γ (fun i => (x i).v.n))
    (hk : Shown Γ (fun i => (x i).v) (fun i => (x i).k))
    (hw : Shown Γ (fun i => (x i).v) (fun i => (x i).R.witness.gens))

include hw in
theorem roots : Shown Γ (fun i => domain (x i)) (fun i => (x i).R.roots) :=
  expand (fun i => (x i).R.witness.group) (fun i => (x i).R.witness.generated) hw

include hn hk in
theorem low : Shown Γ (fun i => domain (x i)) (fun i => (bottom (x i)).gens) := by
  have h := lower (fun i => (x i).π.ker) (fun i => (x i).R.witness.group)
    (fun i => (x i).hk) (fun i => (x i).R.denominator_le) hk
  exact Atom.Pointwise.reduced (fun i => domain (x i)) _ hn h

include hn hk hw

theorem projections (q : Enumerates) :
    Visible Γ (fun i => domain (x i)) (fun i => (x i).R.roots) (fun i => factors (x i)) :=
  q (fun i => domain (x i)) (fun i => (x i).R.roots) (fun i => (x i).R.roots_eq)
    (fun i => bottom (x i)) hn (roots x hw) (low x hn hk)

set_option maxHeartbeats 700000 in
theorem later (q : Enumerates) (a : Rates) :
    Num (Γ.bindFin fun i => (factors (x i)).length) (fun z =>
      bit (((factors (x z.1)).get z.2).later (x z.1).R.roots (x z.1).R.roots_eq = true)) :=
  (a (Γ := Γ.bindFin fun i => (factors (x i)).length)
    (fun z => domain (x z.1)) (fun z => (x z.1).R.roots) (fun z => (x z.1).R.roots_eq)
    (fun z => (factors (x z.1)).get z.2) (projections x hn hk hw q).items).2.2

theorem splitList (q : Enumerates) (a : Rates) (b : Option Bool) :
    Shown Γ (fun i => (x i).v)
      (fun i => (x i).R.partList (x i).v.D (x i).k (x i).hk b) := by
  let D := fun i => domain (x i)
  let B := fun i => bottom (x i)
  let s := fun i => (x i).R.roots
  let p := fun i (y : MapAt (D i)) => decide (some (y.later (s i) (x i).R.roots_eq) ≠ b)
  have hs := roots x hw
  have h := projections x hn hk hw q
  have he := excluded (later x hn hk hw q a) b
  have res := h.intersection (fun i => (x i).R.roots_eq) hn hs p he
    (fun i => GI.Height.Compute.base (D i).D (s i) (B i) b) (baseList (v := D) hn hs B (low x hn hk) b)
  exact flatten (fun i => (x i).v) (fun i => (x i).R.witness.group)
    (fun i => scheduled (D i).D (s i) (x i).R.roots_eq (B i) b) res

end GI.RAM.First.Quartic.Inflation.Affine.Height
