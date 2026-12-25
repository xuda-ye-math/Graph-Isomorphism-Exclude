module

public import Isomorphism.LogSquared.CoordinateRAM.Candidates
public import GIReduce.LogSquared.Coordinates.Transversal
public import GIMachine.First.Image.Locate

@[expose] public section

/-! # Select the same short word for every representative of an automorphism -/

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

open GI.Position.Batches GI.Vector.Affine
variable [∀ i, Nontrivial (M i).V]

include h ha main hp plain in
theorem candidateAt (j : ∀ i, Fin (candidates (C i) (a i)).length)
    (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => u i (((candidates (C i) (a i)).get (j i)).val)) := by
  let l := fun i => candidates (C i) (a i)
  let z := fun i => (l i).map (fun x => u i x.val)
  let k : ∀ i, Fin (z i).length := fun i => ⟨(j i).val,by
    unfold z; rw [List.length_map]; exact (j i).isLt⟩
  apply Word.congr ((candidateList h a ha main hp plain).get h.data.degree (i := k) hj)
  intro i
  simp only [k,List.get_eq_getElem,List.getElem_map]

include h ha in
theorem sameAut (x g : ∀ i, (C i).slotFix (a i))
    (hx : Scan.Table Γ (fun i => u i (x i).val)) (hg : Scan.Table Γ (fun i => u i (g i).val)) :
    Num Γ (fun i => bit (agrees (C i) (a i) (((C i).movingAut (a i)).rangeRestrict (g i))
      (x i) = true)) := by
  have ht := h.activeMatches a ha Γ id id (fun _ _ => rfl) x g hx hg
  apply ht.congr
  intro i
  apply congrArg bit
  apply propext
  rw [matchesAut]
  have he : ((C i).movingAut (a i)).ker = (ProjectiveImage.image ((C i).activeMotion (a i))).ker := by
    ext r
    exact ((C i).fixed_iff _ r).symm
  rw [cosets_iff,he]
  exact cosets_iff _ _ _

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
