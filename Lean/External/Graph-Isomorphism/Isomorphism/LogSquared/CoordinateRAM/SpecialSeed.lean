module

public import Isomorphism.LogSquared.CoordinateRAM.SpecialAccess

@[expose] public section

/-! # Compute the linear seed from the displayed model and the chief data -/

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

variable [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (x : (B i).K), l i x = (show (B i).V from x) 0)

include base
theorem specialSeed :
    TensorPlay.Entries Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i))
      (fun i => let _ := (C i).fieldEquality
        Readout.linearSeed (n := n i) (F := (B i).K)
          ((C i).movingAut_full (a i)) (sourceLists (C i) (a i) (main i))
          (c i) (hn i) (e i).winner (special (B i).table (n i+2)) (l i)) := by
  let ρ := (fun i => Readout.linearReader (n := n i) (F := (B i).K)
        (GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i))
        ((C i).movingAut_full (a i)) (e i).winner (c i) (hn i) (special (B i).table (n i+2)))
  let _ : ∀ i, DecidableEq (M i).powerBase.K := fun i => (C i).fieldEquality
  let _ : ∀ i, DecidableEq (Dual (M i).powerBase.K ((C i).movingSpace (a i))) :=
    fun i => formEq (sourceLists (C i) (a i) (main i)).spans
  have r : ColumnPlay.MatrixAccess Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i)) B ρ := by
    intro β Δ j u g hg y hy γ Θ d w k hk
    exact specialAccess (B := B) (n := n) h a ha main hp plain c hn space e
      j u g hg y (@hy) d w k hk
  have size := slotDim h a ha
  have unit := TensorPlay.startingForms (b := fun i => SlotFrame.display (C i) (a i))
    (h.data.scalarBasis C) size
  intro β Δ j u k hk
  exact ColumnPlay.selectForm (ρ := ρ) (b := fun i => SlotFrame.display (C i) (a i))
    l base space (@r) (h.data.scalarBasis C) size unit j u k hk

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
