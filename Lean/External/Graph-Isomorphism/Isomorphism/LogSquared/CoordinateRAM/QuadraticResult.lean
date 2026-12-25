module

public import Isomorphism.LogSquared.CoordinateRAM.QuadraticSource

@[expose] public section

/-! # Recover the orbit of the selected orthogonal seed -/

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
open GI.LogSquared.Wide.Wire.ModelPlay GI.LogSquared.Classical GI.LogSquared.Classical.Twist.Data GI.LogSquared.Classical.Natural

variable {B : α → Format} {n : α → ℕ} {mark : α → Bits}
    {t : ∀ i, List (Fourth (M i).powerBase.K
      (Dual (M i).powerBase.K ((C i).movingSpace (a i))))}

include h ha hp plain

theorem quadraticResult (v : Space Γ B n) (hm : Word Γ mark) (pos : ∀ i, 0 < n i)
    (src : ∀ i, let _ := (C i).factorEq (a i)
       let _ := (C i).fieldEquality
       Recognized.QuadSource ((C i).movingAut_full (a i)) (sourceLists (C i) (a i) (main i))
         (table (C i) (a i)).all (B i) (n i) (mark i) (t i)) :
    TensorPlay.PairedList Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i)) t := by
  let _ : ∀ i, Fintype (B i).K := fun i => Recognized.fieldList (B i)
  let _ : ∀ i, Algebra (ZMod (B i).p) (B i).K := fun i => Recognized.scalars (B i)
  let l := fun i => Recognized.constant (B i)
  dsimp only [Recognized.QuadSource] at src
  choose A code hq e spec using src
  have z : Grid Γ B n A := (hm.drop (Num.const Γ 2)).congr code
  have size := slotDim h a ha
  exact TensorPlay.seedList (s := fun i => (C i).activeGenerators (a i))
    (b := fun i => SlotFrame.display (C i) (a i))
    (π := fun i => ((C i).movingAut (a i)).rangeRestrict)
    (u := fun i => (u i).comp ((C i).slotFix (a i)).subtype)
    (Q := fun i => SlotFrame.projective (C i) (a i) (main i))
    (cap := fun i => (SlotFrame.size (C i) (a i))^(48+2*GI.CFSG.Scale.outerPower))
    (t := t)
    (x := fun i => let _ := (C i).fieldEquality
      Readout.polarSeed ((C i).movingAut_full (a i)) (sourceLists (C i) (a i) (main i))
        (A i) (hq i) (e i).winner (B i).table (l i))
    (h.data.scalarBasis C) size h.data.degree (quotientInverses h a ha main hp plain)
    (by
      intro β Δ j inc k hk
      exact decodedPolar h a ha main hp plain v z pos e l
        (fun i => Recognized.constant_base (B i)) hq j inc k hk)
    (h.activeGens a ha) (Cap.fixed_power size (48+2*GI.CFSG.Scale.outerPower)) spec

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
