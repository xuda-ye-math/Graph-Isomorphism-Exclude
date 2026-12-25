module

public import Isomorphism.LogSquared.CoordinateRAM.LinkedEntries
public import Isomorphism.LogSquared.CoordinateRAM.MatrixResult

@[expose] public section

/-! # Read each forward action matrix by its row in the winning group table -/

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
    (split : ∀ i, Splits (Q i) (π i))

theorem linkedForward (g : ∀ i, (D i).G) (hg : Scan.Table Γ (fun i => (D i).act (g i))) :
    TensorPlay.Read Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i))
      (fun i => reader (split i) (D i).table.all (g i)) := by
  intro r s hr hs
  let _ : ∀ i, Nontrivial ((C i).movingSpace (a i)) := fun i => SlotFrame.positive (C i) (a i)
  have hd := (h.activeDegree a ha).congr fun i => (SlotFrame.dim (C i) (a i)).symm
  have hw := linkedReader h a ha main hp plain v e Q π link split g hg
  apply (CornerPlay.entry (slotRing h a ha) hd (slotSpace h a ha)
    (fun i => SlotFrame.column (C i) (a i))
    (fun i => (reader (split i) (D i).table.all (g i)).toLinearMap) hw r s hr hs).congr
  intro i
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

theorem linkedAction :
    TensorPlay.TableAction Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i))
      (fun i => (D i).rows) (fun i => reader (split i) (D i).table.all) := by
  intro β Δ l t j hj r s hr hs
  let g := fun z => (D (l z)).rows.get (j z)
  have V := modelPull v t
  have hg : Scan.Table Δ (fun z => (D (l z)).act (g z)) :=
    V.permutation (x := g) (V.rows.get j hj)
  exact linkedForward (h.weaken t) (fun z => a (l z)) (ha.weaken t)
    (fun z => main (l z)) (hp.weaken t) (fun z => plain (l z)) V
    (fun z => e (l z)) (fun z => Q (l z)) (fun z => π (l z)) (fun z => link (l z))
    (fun z => split (l z)) g hg r s hr hs

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
