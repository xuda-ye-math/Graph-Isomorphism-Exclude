module

public import Isomorphism.SingleExponential.Ordinary.Alphabet.Support
public import Isomorphism.SingleExponential.Ordinary.Timing
public import GIReduce.Bound.Height.Rows.Size

@[expose] public section

/-!
# A common alphabet bound for all three marked actions

The short algorithm bounds the number of displayed letters. It does
not require a bound on the order of a large alternating factor.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Simple GI.Tables.Fixed.Recognition

variable {α : Type} {Γ : Formula.Context α} {x : α → Catalogue}

private theorem request_bound (d : ℕ) :
    (Scales.mk d).P ≤ ((Scales.mk d).W + 2)^64 := by
  by_cases hd : 2 ≤ d
  · exact ((Scales.mk d).P_le_W_pow hd).trans
      (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  interval_cases d <;> decide

private theorem short_display {c : ℕ} (aut : ∀ d, ExceptionalOrder.{0} d c)
    (d : α → ℕ) (hw : Num Γ (fun i => (Scales.mk (d i)).W))
    (hn : Num Γ (fun i => (x i).v.n))
    (hg : Shown Γ (fun i => (x i).v) (fun i => (x i).s))
    (he : ∀ i, EmbedsSym (d i) (x i).v.G) : Display Γ x := by
  have big := First.Cap.fixed_power (hw.add (Num.const _ 2)) 64
  refine ⟨hn,hg,_,First.Cap.fixed_power big (sparseExponent c 0),?_⟩
  intro i
  exact ((x i).alpha.size (aut _) (he i)).trans (Nat.pow_le_pow_left (request_bound _) _)

variable {machineTime : ℕ → ℕ} [clock : Timing machineTime]

theorem display (d : α → ℕ) (hw : Num Γ (fun i => Timing.work (d i)))
    (hn : Num Γ (fun i => (x i).v.n))
    (hg : Shown Γ (fun i => (x i).v) (fun i => (x i).s))
    (he : ∀ i, EmbedsSym (d i) (x i).v.G)
    (hc : ∀ i, (x i).cap = GI.Enumeration.workScale (d i)) : Display Γ x := by
  unfold Timing.work at hw
  cases e : clock.method with
  | direct =>
    rw [e] at hw
    have r : Data Γ x := ⟨hn,hg,hw.congr fun i => (hc i).symm⟩
    exact ⟨hn,hg,_,r.size,fun _ => le_rfl⟩
  | chart main =>
    rw [e] at hw
    exact short_display (fun _ => main.aut.order) d hw hn hg he

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue
