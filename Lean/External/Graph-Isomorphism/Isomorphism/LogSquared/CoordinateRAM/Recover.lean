module

public import Isomorphism.LogSquared.CoordinateRAM.Motion
public import Isomorphism.LogSquared.CoordinateRAM.Render

@[expose] public section

/-! # Reduction of ordered rendering to moving data and genuine fixed answers -/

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

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

def SizesVisible : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob),
    ChartData Γ y → ActiveValues Γ y (fun b => subWidth (y b)) ∧
      ActiveValues Γ y (fun b => extraWidth (y b))

include h in
theorem permutation (w : Widths Γ y) (test : MovingVisible) (g : ∀ b, (y b).N.G)
    (hg : Scan.Table Γ (fun b => (y b).act (g b))) :
    Scan.Table Γ (fun b => (action (y b)).toPerm (g b)) := by
  apply Affine.ChiefScan.recover (m := fun b => (positions (y b)).length) _ (rowCount h w)
  intro β Δ e inc i j hi hj
  exact testImage (h.pull _ inc) (w.pull _ inc) (fun b => g (e b))
    (Word.weaken hg inc) i j hi hj test

theorem labels (sizes : SizesVisible) (test : MovingVisible) : LabelsVisible := by
  intro α Γ y h
  obtain ⟨a,t⟩ := sizes y h
  have w : Widths Γ y := by exact widths h a t
  refine ⟨rowCount h w,?_⟩
  let l := fun b => (y b).N.gens
  let n := fun b => (l b).length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply permList (m := fun b => (positions (y b)).length) l
    (fun b => (action (y b)).toPerm) h.data.count
  exact permutation (h.pull _ inc) (w.pull _ inc) test (fun z => (l z.1).get z.2)
    ((h.data.liftFin n).generator Sigma.snd (Num.finIndex Γ n))

theorem recover_table (sizes : SizesVisible) (test : MovingVisible) (f : FixedVisible) : Renders :=
  renders (labels sizes test) f

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
