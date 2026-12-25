module

public import Isomorphism.LogSquared.CoordinateRAM.AmbientRows
public import Isomorphism.LogSquared.CoordinateRAM.StartForms
public import GIReduce.LogSquared.Coordinates.PolarSeed

@[expose] public section

/-! # Recover the polar seed from the decoded presentation and elementary arithmetic -/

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
open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
variable [∀ i, Nontrivial (M i).V]
open GI.LogSquared.Wide.Wire.ModelPlay

variable {B : α → Format} {n : α → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (B i).K}
    (s : Space Γ B n) (z : Grid Γ B n A) (pos : ∀ i, 0 < n i)
    (e : ∀ i, let _ := (C i).factorEq (a i)
      Decoded (table (C i) (a i)).all (ModelPlay.omegaGroup (B i) (A i)).table)

open GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
include h ha hp plain s z pos

variable [∀ i, Fintype (B i).K] [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (x : (B i).K), l i x = (show (B i).V from x) 0)
    (hq : ∀ i, PolarPlay.nonsingular (quadratic (A i)))
include base

theorem decodedPolar :
    TensorPlay.Entries Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i))
      (fun i => let _ := (C i).fieldEquality
        Readout.polarSeed ((C i).movingAut_full (a i)) (sourceLists (C i) (a i) (main i))
          (A i) (hq i) (e i).winner (B i).table (l i)) := by
  let _ : ∀ i, DecidableEq (M i).powerBase.K := fun i => (C i).fieldEquality
  let _ : ∀ i, DecidableEq (Dual (M i).powerBase.K ((C i).movingSpace (a i))) :=
    fun i => formEq (sourceLists (C i) (a i) (main i)).spans
  have t := decodedOmega h a ha main hp plain s z pos e
  have u := PolarPlay.ambientRows t l base (h.data.scalarBasis C) s z hq
  have size := slotDim h a ha
  have unit := TensorPlay.startingForms (b := fun i => SlotFrame.display (C i) (a i))
    (h.data.scalarBasis C) size
  intro β Δ j v k hk
  exact u.seed (h.data.scalarBasis C) size unit j v k hk

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
