module

public import Isomorphism.LogSquared.CoordinateRAM.Axes

@[expose] public section

/-! # One mixed-radix digit from a bounded physical index -/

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

abbrev Widths (Γ : Formula.Context α) (y : α → ChiefJob) :=
  Radix.Entries (Γ := Γ) (fun b => radix (y b)) (fun b => axes (y b))

variable (w : Widths Γ y)
include h w

theorem rowCount : Num Γ (fun b => (positions (y b)).length) := by
  let n := fun b => (axes (y b)).length
  exact Radix.size (fun b => radix (y b)) (fun b => axes (y b)) (bound h)
    (fun b => cap (y b)) (length h)
    (w (Δ := Γ.bindFin n) Sigma.fst ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ n))

theorem digit (i : ∀ b, Index (y b))
    (j : ∀ b, Fin (axes (y b)).length)
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => ((positions (y b)).get (i b) ((axes (y b)).get (j b))).val) :=
  Radix.digit (fun b => radix (y b)) (fun b => axes (y b)) (bound h)
    (fun b => cap (y b)) w (length h) (fun b => (Physical.axes_spec (y b).D).nodup)
    (k := i) hi (j := j) hj

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
