module

public import Isomorphism.LogSquared.CoordinateRAM.PickLift

@[expose] public section

/-! # Read the canonical lifted word by an ordered kernel comparison -/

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

variable [∀ i, Nontrivial (M i).V]
include h ha hp main plain

theorem firstWord (g : ∀ i, (C i).slotFix (a i))
    (hg : Scan.Table Γ (fun i => u i (g i).val)) :
    Scan.Table Γ (fun i => u i (firstLift (C i) (a i)
      (((C i).movingAut (a i)).rangeRestrict (g i))).val) := by
  let l := fun i => candidates (C i) (a i)
  let k := fun i => (l i).length
  let t := fun i => ((C i).movingAut (a i)).rangeRestrict (g i)
  let q := fun i => agrees (C i) (a i) (t i)
  have hk : Num Γ k := (candidateList h a ha main hp plain).count.congr
    fun _ => List.length_map _
  have hw := candidateAt (h.liftFin k) (fun z => a z.1) (ha.liftFin k)
    (fun z => main z.1) (hp.liftFin k) (fun z => plain z.1) Sigma.snd (Num.finIndex _ _)
  have ht := sameAut (h.liftFin k) (fun z => a z.1) (ha.liftFin k)
    (fun z => (l z.1).get z.2) (fun z => g z.1) hw (Word.liftFin hg k)
  obtain ⟨j,hj,e⟩ := Image.find_some (l := l) (q := q) hk ht
    (fun i => orderedLift (C i) (a i) (main i) (t i))
  exact Word.congr (candidateAt h a ha main hp plain j hj)
    (fun i => congrArg (fun x : (C i).slotFix (a i) =>
      (Codec.permutation _).put (u i x.val)) (e i))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
