module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Digits
public import GIMachine.First.Atom.Pointwise.Select
public import GIMachine.First.Cap.Log
public import GIMachine.Quartic.Affine.Spectral.Slot
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Mask

@[expose] public section

/-!
# Numbering retained subsets

A capped binary counter visits every mask once. The stable weight filter emits
one value for each retained mask, in the order used for the joint labels.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers.Masks

open Formula Image GI.RAM.Quartic LabelScheme
open GI.Vector.Coordinates.Decompose.Effective.Binary
open GI.Vector.Coordinates.Decompose.Effective.Binary renaming rows → masks

variable {α : Type} {Γ : Context α} {n t w : α → ℕ}
    (hn : Num Γ n) (hw : Num Γ w) (cap : ∀ i, 2 ^ n i ≤ w i)

include hn hw cap

theorem read (r : ∀ i, Fin (masks (n i)).length) (hr : Num Γ (fun i => (r i).val))
    (v : ∀ i, Fin (n i)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (v i ∈ subset (n i) ((masks (n i)).get (r i)))) := by
  obtain ⟨j,hj,he⟩ := Spectral.At.ofFin (r := v) hv
  have hd := Radix.digit (fun i (_ : Fin (n i)) => 2) (fun i => List.finRange (n i))
    hw (fun i => (rows_length _).le.trans (cap i))
    (fun _ _ _ _ => Num.const _ 2) (hn.congr fun _ => List.length_finRange.symm)
    (fun _ => List.nodup_finRange _) (k := r) hr (j := j) hj
  apply (bit_eq_num hd (Num.const _ 1)).congr
  intro i
  rw [he i,member]
  exact congrArg bit (propext (Fin.val_inj (a := (masks (n i)).get (r i) (v i)) (b := (1 : Fin 2))))

theorem weight (r : ∀ i, Fin (masks (n i)).length) (hr : Num Γ (fun i => (r i).val)) :
    Num Γ (fun i => (subset (n i) ((masks (n i)).get (r i))).card) := by
  apply SetWord.card
  exact SetWord.make hn (read (hn.liftFin n) (hw.liftFin n) (fun z => cap z.1)
    (fun z => r z.1) (hr.liftFin n) Sigma.snd (Num.finIndex _ _))

theorem emit (ht : Num Γ t) (f : ∀ i, Finset (Fin (n i)) → ℕ)
    (hf : Num (Γ.bindFin fun i => (masks (n i)).length)
      (fun z => f z.1 (subset (n z.1) ((masks (n z.1)).get z.2)))) :
    Word Γ (fun i => Codec.nat.list.put
      ((labels (n i) (t i)).map fun B => f i B.val)) := by
  let l := fun i => (masks (n i)).length
  have len : Num Γ l := (Cap.capped hw hn).congr fun i =>
    (min_eq_right (cap i)).trans (rows_length _).symm
  have card := weight (hn.liftFin l) (hw.liftFin l) (fun z => cap z.1)
    Sigma.snd (Num.finIndex Γ l)
  have sel := Atom.Pointwise.select (l := fun i => masks (n i))
    (fun i r => (subset (n i) r).card == t i)
    (fun i r => Codec.nat.put (f i (subset (n i) r))) len
    ((card.iteEq (ht.liftFin l) (Num.const _ 1) (Num.const _ 0)).congr fun z => by simp)
    hf.put
  apply sel.congr
  intro i
  change _ = Codec.nat.list.put ((labels (n i) (t i)).map (f i ∘ Subtype.val))
  rw [← List.map_map,GI.Vector.Coordinates.Decompose.Effective.Binary.values,selected,List.filter_map]
  simp only [Codec.list,List.length_map,List.flatMap_map,Function.comp_def]

theorem count (ht : Num Γ t) : Num Γ (fun i => (labels (n i) (t i)).length) :=
  (Restrict.count_num (xs := fun i => (labels (n i) (t i)).map fun _ => 0)
    (emit hn hw cap ht (fun _ _ => 0) (Num.const _ 0))).congr fun _ => List.length_map _

theorem mem (ht : Num Γ t)
    (k : ∀ i, Fin (labels (n i) (t i)).length) (hk : Num Γ (fun i => (k i).val))
    (v : ∀ i, Fin (n i)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (v i ∈ ((labels (n i) (t i)).get (k i)).val)) := by
  let l := fun i => (masks (n i)).length
  have sel := emit hn hw cap ht (fun i B => bit (v i ∈ B))
    (read (hn.liftFin l) (hw.liftFin l) (fun z => cap z.1)
      Sigma.snd (Num.finIndex Γ l) (fun z => v z.1) (hv.liftFin l))
  exact position (fun i => labels (n i) (t i)) (fun i B => bit (v i ∈ B.val))
    sel (k := k) hk

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers.Masks
