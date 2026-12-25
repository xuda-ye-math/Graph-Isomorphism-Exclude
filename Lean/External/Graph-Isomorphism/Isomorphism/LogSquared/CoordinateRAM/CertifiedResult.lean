module

public import Isomorphism.LogSquared.CoordinateRAM.LinkedAction
public import Isomorphism.LogSquared.CoordinateRAM.SlotList
public import GIReduce.LogSquared.Coordinates.CertifiedFamilies

@[expose] public section

/-! # Realize the certified search using the decoded table and the original slot generators -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.First.Quartic.Inflation.Affine
open scoped _root_.Classical

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

variable (main : ∀ _ : α, GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (d i)).P))
    (plain : ∀ i, ¬compress (C i) (a i))

open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
variable [∀ i, Nontrivial (M i).V]
open GI.LogSquared.Wide.Wire.ModelPlay

variable {B : α → Format} {n : α → ℕ} {D : α → Presentation}
    {R : ∀ i, RepresentationOf (B i) (n i) (D i)}
    (v : CoordinateTable Γ B n D R)

open GI.LogSquared.Classical GI.LogSquared.Classical.Twist.Data GI.LogSquared.Classical.Natural
variable {A : α → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, MulAction (D i).G (A i)] {l : ∀ i, List (A i)}
    {t : ∀ i, List (Fourth (M i).powerBase.K
      (Dual (M i).powerBase.K ((C i).movingSpace (a i))))}
    (src : ∀ i, let _ := (C i).factorEq (a i)
       let _ := (C i).fieldEquality
       Readout.Certified ((C i).movingAut_full (a i)) (sourceLists (C i) (a i) (main i))
         (table (C i) (a i)).all (SlotFrame.display (C i) (a i)) (D i).table (l i) (t i))
include h ha hp plain v src

theorem certifiedResult
    (hi : Num Γ (fun i => (MatrixSearch.labels (l i) (SlotFrame.size (C i) (a i))).length))
    (fixes : TensorPlay.FixesItem Γ (fun i => (D i).rows)
      (fun i => MatrixSearch.labels (l i) (SlotFrame.size (C i) (a i)))) :
    TensorPlay.PairedList Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i)) t := by
  dsimp only [Readout.Certified] at src
  choose e perfect split bound eq using src
  let _ : ∀ i, Group.IsPerfect (D i).G := perfect
  let _ : ∀ i, Fintype (D i).G := fun i => Fintype.ofList (D i).rows (D i).table.all
  let Q := fun i => GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i)
  let μ := fun i => toInner (e i).readout ((C i).movingAut_full (a i))
  let ρ := fun i => reader (split i) (D i).table.all
  let _ : ∀ i, DecidableEq (M i).powerBase.K := fun i => (C i).fieldEquality
  rw [funext eq]
  refine TensorPlay.matrixResult (b := fun i => SlotFrame.display (C i) (a i))
    (table := fun i => (D i).rows) (ρ := ρ)
    (π := fun i => ((C i).movingAut (a i)).rangeRestrict)
    (u := fun i => (u i).comp ((C i).slotFix (a i)).subtype)
    (Q := Q) (μ := μ) (gens := fun i => (C i).activeGenerators (a i)) (l := l)
    (h.data.scalarBasis C) (slotDim h a ha) h.data.degree
    (quotientInverses h a ha main hp plain) (h.activeGens a ha) v.rows.count ?_
    bound hi (@fixes)
  intro β Δ d inc j hj r s hr hs
  exact linkedAction h a ha main hp plain v e Q μ (fun _ _ => rfl) split d inc j hj r s hr hs

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
