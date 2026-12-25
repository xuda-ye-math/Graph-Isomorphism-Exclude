module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Matrix
public import GIMachine.Quartic.Affine.Spectral.Entry
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Digits

@[expose] public section

/-!
# Reading each factor in the original chief order

A slot is located by its chief-layer number. Its spectral projector
is selected by the corresponding digit of the requested row.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} [∀ i, Nontrivial (M i).V] (h : Layers Γ u x C)

include h

omit [∀ i, Nontrivial (M i).V] in
theorem fourthLength : Num Γ (fun i => (M i).fourthRows.length) :=
  Spectral.fourthLength (h.data.ambientLength C)

private theorem planar (j : ∀ i, (C i).otherSlots)
    (hj : Num Γ (fun i => (j i).val.val)) (ha : ∀ i, 2 ≤ (C i).nativeDim (j i).val)
    (a : ∀ i, Fin ((C i).lineCount (j i))) (hn : Num Γ (fun i => (a i).val)) :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => (C i).localMatrix (j i) (a i)) := by
  let r := fun i => (C i).atPlane (j i) (ha i) (a i)
  have hr : Num Γ (fun i => (r i).val) := hn.congr fun i => by simp [r,Frame.Chief.atPlane]
  apply Word.congr (h.data.planeMatrix h.view C j ha
    (h.survey.level (fun i => (j i).val.castSucc) hj)
    (h.survey.level (fun i => (j i).val.succ) (hj.add (Num.const _ 1))) (i := r) hr)
  intro i
  exact congrArg (Spectral.encode (C i).scalarBasis (M i).fourthRows)
    ((C i).localMatrix_plane (j i) (ha i) (a i)).symm

theorem localMatrix (j : ∀ i, (C i).otherSlots)
    (hj : Num Γ (fun i => (j i).val.val))
    (a : ∀ i, Fin ((C i).lineCount (j i))) (hn : Num Γ (fun i => (a i).val)) :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => (C i).localMatrix (j i) (a i)) := by
  let good := fun i => 2 ≤ (C i).nativeDim (j i).val
  have size := h.dimension (fun i => (j i).val) hj
  have flag : Num Γ (fun i => bit (good i)) := by
    apply ((Num.const Γ 2).iteLe size (Num.const _ 1) (Num.const _ 0)).congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  apply cases_word (P := good) flag
  · let e := @Subtype.val α good
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact (h.weaken inc).planar (fun z => j (e z)) (hj.reindex e) (fun z => z.property)
      (fun z => a (e z)) (hn.reindex e)
  · let e := @Subtype.val α (fun i => ¬good i)
    have t := Spectral.Table.constOne (h.data.scalarBasis C) h.fourthLength
      (fun i => (M i).fourthRows_spec)
    apply (Word.reindex t e).congr
    intro z
    exact congrArg (Spectral.encode (C z.val).scalarBasis (M z.val).fourthRows)
      ((C z.val).localMatrix_single (j z.val) z.property (a z.val)).symm

theorem matrixAt {r : ∀ i, Fin (C i).lineRows.length}
    {j : ∀ i, Fin (C i).lineSlots.length}
    (hr : Num Γ (fun i => (r i).val)) (hj : Num Γ (fun i => (j i).val)) :
    Spectral.Table Γ (fun i => (C i).scalarBasis) (fun i => (M i).fourthRows)
      (fun i => (C i).localMatrix ((C i).lineSlots.get (j i))
        ((C i).lineRows.get (r i) ((C i).lineSlots.get (j i)))) :=
  h.localMatrix (fun i => (C i).lineSlots.get (j i)) (h.lineAt (j := j) hj)
    _ (h.coordinate (r := r) (j := j) hr hj)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

