module

public import Isomorphism.LogSquared.CoordinateRAM.LinkedDual
public import Isomorphism.LogSquared.ModelRAM.Covers
public import GIReduce.LogSquared.Coordinates.LinearReader

@[expose] public section

/-! # Read the special linear action from its determinant-one matrix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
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

open GI.FiniteAlgebra Module Matrix GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.LogSquared.Wide.Wire.ModelPlay
open scoped MatrixGroups

variable [∀ i, Nontrivial (M i).V] {B : α → Format} {n : α → ℕ}
    [∀ i, Fintype (B i).K] (c : ∀ _ : α, CoverFacts) (hn : ∀ i, 5 ≤ n i + 2)
    (space : Space Γ B (fun i => n i + 2))
    (e : ∀ i, let _ := (C i).factorEq (a i)
      Decoded (table (C i) (a i)).all (special (B i).table (n i + 2)))

include h ha main hp plain space

set_option maxHeartbeats 300000 in
theorem specialForm (g : ∀ i, SL(n i+2,(B i).K))
    (hg : Grid Γ B (fun i => n i+2) (fun i => (g i).val))
    (y : ∀ i, Dual (M i).powerBase.K ((C i).movingSpace (a i)))
    (hy : TensorPlay.Entries Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i)) y) :
    TensorPlay.Entries Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i))
      (fun i => Readout.linearReader (n := n i) (F := (B i).K)
        (GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i))
        ((C i).movingAut_full (a i)) (e i).winner (c i) (hn i)
        (special (B i).table (n i+2)) (g i) (y i)) := by
  let _ : ∀ i, Fintype (sl (B i) (n i+2)).G := fun i => (inferInstance : Fintype SL(n i+2,(B i).K))
  let _ : ∀ i, Group.IsPerfect (sl (B i) (n i+2)).G := fun i =>
    perfect_cover (B i).K (n := n i) (by have := hn i; omega)
  have hs (i) : CentralSections.{0} (sl (B i) (n i+2)).G :=
    (c i).sl (F := (B i).K) (n := n i) (by have := hn i; omega)
  let A := fun i => GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i)
  let Q := fun i => (A i).comap (forgetName (e i).winner ((C i).movingAut (a i)).range)
  let π := fun i => innerMap (n := n i) (F := (B i).K)
    (rename_inner (e i).winner ((C i).movingAut_full (a i)))
  have v := space.specialTable (fun _ => Nat.succ_pos _)
  have w := CoordinateTable.permutation (u := B) (m := fun i => n i+2)
    (d := fun i => sl (B i) (n i+2)) (r := fun i => specialMap (B i) (n i+2))
    (x := fun i => g i) v hg
  intro β Δ l inc j hj
  have hw := linkedDual (D := fun i => sl (B i) (n i+2)) (B := B) (n := fun i => n i+2)
    (R := fun i => specialMap (B i) (n i+2)) h a ha main hp plain v e Q π
    (fun i => Readout.linear_link (n := n i) (F := (B i).K) (A i)
      ((C i).movingAut_full (a i)) (e i).winner)
    (fun i => CentralSections.projective (hs i) _ _) g w
    (fun i => CentralSections.projective (hs i) _ _) y (@hy) l inc j hj
  exact hw

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
