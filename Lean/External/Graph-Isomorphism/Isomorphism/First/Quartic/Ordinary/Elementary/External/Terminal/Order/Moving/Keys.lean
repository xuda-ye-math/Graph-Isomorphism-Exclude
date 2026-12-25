module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Projection
public import GIMachine.Quartic.Affine.Spectral.Index
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Columns
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Address

@[expose] public section

/-!
# The two address columns of the active list

The first column gives the original chief layer. The second is
the position of the simple kernel in that layer. Both columns
use exactly the concatenated order of the separately computed lists.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)

private theorem column_at {X Y : Type} (xs : List X) (e : X ≃ Y)
    (k : Fin (xs.map e).length) (f : X → ℕ) :
    field (GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.column xs f) k.val =
      f (e.symm ((xs.map e).get k)) := by
  have h : k.val < (xs.map f).length := by
    exact k.isLt.trans_eq ((List.length_map _).trans (List.length_map _).symm)
  rw [GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.column,field_fields _ _ h,
    List.getElem_map,List.get_eq_getElem,List.getElem_map,Equiv.symm_apply_apply]

private theorem mapLength {X : α → Type} (xs : ∀ i, List (X i)) (f : ∀ i, X i → ℕ)
    (hw : Word Γ (fun i => Codec.nat.list.put ((xs i).map (f i)))) :
    Num Γ (fun i => (xs i).length) :=
  (Restrict.count_num (xs := fun i => (xs i).map (f i)) hw).congr fun _ => List.length_map _

include h

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

omit [∀ i, DecidableEq (P i)] in
theorem factorLength : Num Γ (fun i => (C i).factorSlots.length) :=
  mapLength (fun i => (C i).factorSlots) (fun _ j => j.val.val) h.factors

omit [∀ i, DecidableEq (P i)] in
theorem factorAt {j : ∀ i, Fin (C i).factorSlots.length} (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((C i).factorSlots.get (j i)).val.val) :=
  position (fun i => (C i).factorSlots) (fun _ a => a.val.val) h.factors (k := j) hj

theorem activeLength : Num Γ (fun i => (C i).activeRows.length) := by
  let n := fun i => (C i).factorSlots.length
  have w := h.liftFin n
  have t := (w.activeMaps (fun z => (C z.1).factorSlots.get z.2)
    (w.factorAt (j := Sigma.snd) (Num.finIndex Γ n))).count
  apply (Num.sumFin h.factorLength
    (f := fun i j => ((C i).activeMaps ((C i).factorSlots.get j)).maps.length) t).congr
  intro i
  rw [Frame.Chief.activeRows,List.length_map]
  exact (sigma_length (C i).factorSlots (fun j => ((C i).activeMaps j).maps.length)).symm

theorem activeCells (a : ∀ i, (C i).activeSlots)
    (ha : Spectral.At Γ (fun i => (C i).activeRows) a) :
    Num Γ (fun i => ((C i).activeRead.symm (a i)).1.val.val) ∧
    Num Γ (fun i => ((C i).activeRead.symm (a i)).2.val) := by
  obtain ⟨k,hk,eq⟩ := ha
  let n := fun i => (C i).factorSlots.length
  let j := fun z : Σ i, Fin (n i) => (C z.1).factorSlots.get z.2
  let m := fun z => ((C z.1).activeMaps (j z)).maps.length
  have w := h.liftFin n
  have hj := w.factorAt (j := Sigma.snd) (Num.finIndex Γ n)
  have hm := (w.activeMaps j hj).count
  have read : ∀ f : ∀ i, (C i).ActiveKey → ℕ,
      Num ((Γ.bindFin n).bindFin m) (fun z => f z.1.1 ⟨j z.1,z.2⟩) →
      Num Γ (fun i => f i ((C i).activeRead.symm (a i))) := by
    intro f hf
    have hor := tabulate hm (fun z b => Codec.nat.put (f z.1 ⟨j z,b⟩)) hf.put
    have hw := Restrict.flatMap_word (l := fun i => (C i).factorSlots)
      (f := fun i x => (List.finRange ((C i).activeMaps x).maps.length).flatMap
        fun b => Codec.nat.put (f i ⟨x,b⟩)) h.factorLength hor
    apply (hw.field hk).congr
    intro i
    rw [← sigma_column (C i).factorSlots (fun x => ((C i).activeMaps x).maps.length) (f i)]
    rw [← eq i]
    exact column_at (C i).activeKeys (C i).activeRead (k i) (f i)
  exact ⟨read (fun _ u => u.1.val.val) (hj.liftFin m),
    read (fun _ u => u.2.val) (Num.finIndex (Γ.bindFin n) m)⟩

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

