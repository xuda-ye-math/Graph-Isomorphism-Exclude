module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionColumns

@[expose] public section

/-! # Evaluate genuine group elements before measuring the projected source and target -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (s : ∀ b, (rowProjection (y b) (i b)).Split)
    (t : Projected Γ i s)

theorem Projected.pull {i : ∀ b, Index (y b)} {s : ∀ b, (rowProjection (y b) (i b)).Split}
    (p : Projected Γ i s) {β : Type} {Δ : Formula.Context β}
    (e : β → α) (inc : Inclusion Γ Δ e) :
    Projected Δ (y := fun b => y (e b)) (fun b => i (e b)) (fun b => s (e b)) :=
  by
    unfold Projected at p ⊢
    exact p.weaken inc

include h t in
theorem splitAction (v : ∀ b, (y b).N.V) (hv : Word Γ (fun b => (y b).row (v b)))
    (g : ∀ b, stabilizerAt (y b) (i b))
    (hg : Scan.Table Γ (fun b => rowAct (y b) (i b) (g b))) :
    Word Γ (fun b => Elimination.row (splitTests (y b) (i b) (s b)).tests
      (((family (y b)).fixed (atRow (y b) (i b))).act (g b)
        (GenuineRow.sample (family (y b)) (atRow (y b) (i b)) (v b)))) := by
  let f := fun b => (g b).val
  have ev := (h.data.evaluate (fun b => (y b).view.faithful) f hg).1
  have tr := Affine.Change.on_vector h.data f v ev hv
  apply (splitPower h i s t (fun b => (y b).N.action.act (f b) (v b)) tr).congr
  intro b
  exact congrArg (Elimination.row (splitTests (y b) (i b) (s b)).tests)
    (joined_action (y b).D (y b).covers (y b).main (atRow (y b) (i b)) (g b) (v b)).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
