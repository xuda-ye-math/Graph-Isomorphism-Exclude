module

public import Isomorphism.LogSquared.CoordinateRAM.Columns
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Keys
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Digits

@[expose] public section

/-! # A uniform bound and visible axis count for physical rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

abbrev axes (y : ChiefJob) := Physical.axes y.D
abbrev radix (y : ChiefJob) := Physical.radix y.D y.covers y.main

theorem cap (y : ChiefJob) : (positions y).length ≤ y.size ^ Top.rowsPower :=
  (Physical.row_count y.D y.covers y.main).trans_le
    ((bounds y.D y.covers y.main).1.trans
      (Nat.pow_le_pow_left (Top.weight.trans (dimension y)) Top.rowsPower))

def layers (h : ChartData Γ y) :
    Affine.ChiefScan.Layers Γ (M := fun b => (y b).N)
      (fun b => (y b).act) (fun b => (y b).job) (fun b => (y b).D) :=
  ⟨h.data,fun b => (y b).view,h.chain⟩

private theorem power {n : α → ℕ} (hn : Num Γ n) (k : ℕ) :
    Num Γ (fun b => n b ^ k) := by
  induction k with
  | zero => exact (Num.const Γ 1).congr fun _ => (pow_zero _).symm
  | succ k ih => exact (ih.mul hn).congr fun _ => (pow_succ _ _).symm

include h

theorem bound : Num Γ (fun b => (y b).size ^ Top.rowsPower) :=
  power h.size _

theorem length : Num Γ (fun b => (axes (y b)).length) := by
  have a := (layers h).activeLength
  have o := (layers h).lineLength
  apply (((a.mul (Num.const Γ 4)).add o).add a).congr
  intro b
  simp only [axes,Physical.axes,GI.Vector.Affine.Frame.Chief.axes,Digit.axes,
    List.length_map,List.length_append,List.length_product,List.length_finRange]

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
