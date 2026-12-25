module

public import Isomorphism.LogSquared.CoordinateRAM.LinkedEntries
public import Isomorphism.LogSquared.CoordinateRAM.DualEntries
public import GIReduce.LogSquared.Coordinates.DualReader

@[expose] public section

/-! # Calculate the exact contragredient on any displayed form -/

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

variable {B : α → Format} {n : α → ℕ} {D : α → Presentation}
    {R : ∀ i, RepresentationOf (B i) (n i) (D i)}
    (v : CoordinateTable Γ B n D R)
    (e : ∀ i, let _ := (C i).factorEq (a i)
      Decoded (table (C i) (a i)).all (D i).table)

include h ha main hp plain v

open GI.FiniteAlgebra GI.LogSquared.Classical.Natural
variable {J : α → Type} [∀ i, Group (J i)]
    (Q : ∀ i, ProjectiveRight (M i).powerBase.K (J i) ((C i).movingSpace (a i)))
    (π : ∀ i, (D i).G →* J i)
    (link : ∀ i g, (Q i).act (π i g) =
      (GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i)).act
        (innerAction ((C i).movingAut_full (a i)) ((e i).readout g)))

include link

open GI.LogSquared.Classical
variable [∀ i, Fintype (D i).G] [∀ i, Group.IsPerfect (D i).G]
    (split : ∀ i, Splits (Q i) (π i)) (g : ∀ i, (D i).G)
    (hg : Scan.Table Γ (fun i => (D i).act (g i)))

include hg

include split
theorem linkedDual (hd : ∀ i, Splits (dualAction (Q i)) (π i))
    (y : ∀ i, Dual (M i).powerBase.K ((C i).movingSpace (a i)))
    (hy : TensorPlay.Entries Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i)) y) :
    TensorPlay.Entries Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i))
      (fun i => reader (hd i) (D i).table.all (g i) (y i)) := by
  have eq : (fun i => reader (hd i) (D i).table.all (g i) (y i)) =
      (fun i => (reader (split i) (D i).table.all (g i)).symm.dualMap (y i)) := by
    funext i
    rw [Peel.reader_dual (Q i) (π i) (split i) (D i).table.all (hd i)]
    rfl
  rw [eq]
  intro β Δ l w j hj
  let k := fun z => SlotFrame.size (C (l z)) (a (l z))
  have inc : Inclusion Δ (Δ.bindFin k) Sigma.fst := ⟨some, fun _ _ => rfl⟩
  let r := chain w inc
  let t := fun z : Σ b, Fin (k b) => l z.1
  apply TensorPlay.movedValue (b := fun z => SlotFrame.display (C (l z)) (a (l z)))
    (a := fun z => (reader (split (l z)) (D (l z)).table.all (g (l z))).symm)
    (g := fun z => y (l z)) ((h.data.scalarBasis C).weaken w)
    ((h.activeDegree a ha).congr (fun i => (SlotFrame.dim (C i) (a i)).symm) |>.weaken w)
    _ (hy.weaken w) j hj
  exact linkedEntries (h.weaken r) (fun z => a (t z)) (ha.weaken r)
    (fun z => main (t z)) (hp.weaken r) (fun z => plain (t z)) (modelPull v r)
    (fun z => e (t z)) (fun z => Q (t z)) (fun z => π (t z)) (fun z => link (t z))
    (fun z => split (t z)) (fun z => g (t z)) (Word.weaken hg r)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
