module

public import Isomorphism.LogSquared.CoordinateRAM.SpecialForm
public import Isomorphism.LogSquared.CoordinateRAM.StartForms
public import Isomorphism.LogSquared.CoordinateRAM.TensorAction
public import GIReduce.LogSquared.Coordinates.ReadInputs

@[expose] public section

/-! # Use the exact special linear reader in all contexts of the column scan -/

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

theorem specialAccess :
    ColumnPlay.MatrixAccess Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i)) B
      (fun i => Readout.linearReader (n := n i) (F := (B i).K)
        (GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i))
        ((C i).movingAut_full (a i)) (e i).winner (c i) (hn i) (special (B i).table (n i+2))) := by
  intro β Δ r v g hg y hy γ Θ d w j hj
  exact specialForm (B := fun z => B (r z)) (n := fun z => n (r z))
    (h.weaken v) (fun z => a (r z)) (ha.weaken v) (fun z => main (r z))
    (hp.weaken v) (fun z => plain (r z)) (fun z => c (r z)) (fun z => hn (r z))
    (ColumnPlay.spacePull space v) (fun z => e (r z)) g hg y (@hy) d w j hj

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
