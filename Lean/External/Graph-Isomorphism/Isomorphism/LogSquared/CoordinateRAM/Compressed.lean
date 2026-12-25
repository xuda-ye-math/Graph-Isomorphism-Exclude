module

public import Isomorphism.LogSquared.CoordinateRAM.SubsetCompare

@[expose] public section

/-! # The four exact tests for a moving compressed slot -/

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

open GI.RAM.First.Quartic.Inflation.Affine
variable (w : Widths Γ y) (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (hl : ∀ i, compress (y i).D (a i))

variable (s : ∀ i, Index (y i)) (hs : Num Γ (fun i => (s i).val))
    (g : ∀ i, (y i).N.G) (hg : Scan.Table Γ (fun i => (y i).act (g i)))

open GI.RAM.First.Quartic.LabelScheme
include h w hr hs ha hg hl in
theorem compressed :
    Num Γ (fun i => bit (matchesAt (y i) (g i) (r i) (s i) (a i))) := by
  let k := fun _ : α => 4
  let inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have ht := sameSet (h.pull _ inc) (w.pull _ inc) (fun z => r z.1) (hr.liftFin k)
    (fun z => a z.1) (ha.liftFin k) (fun z => hl z.1) (fun z => s z.1) (hs.liftFin k)
    (fun z => g z.1) (Word.liftFin hg k) Sigma.snd (Num.finIndex Γ k)
  let q := fun i => Physical.agreesOn (y i).D (y i).covers (y i).main (r i) (s i)
    (g i) (a i) (hl i)
  exact (bit_forall (q := q) (Num.const Γ 4) ht).congr fun i =>
    congrArg bit (propext (Physical.compressed _ _ _ _ _ _ _ (hl i)).symm)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
