module

public import Isomorphism.SingleExponential.Auxiliary.Replay.TreeUpdate

@[expose] public section

/-!
# Child masks and their physical labels

A child is a strict subset with no larger proper node in between.
The test scans only the compact transmitted list. Filtering keeps the
order used by the local permutation representation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.TreeWire

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Affine.Chart.Letters

variable {α : Type} {Γ : Context α} (p : α → Instance)

theorem subset (u w : ∀ i, Finset (p i).X)
    (hu : Cover.Shown Γ (fun i => board (p i)) u)
    (hw : Cover.Shown Γ (fun i => board (p i)) w) :
    Num Γ (fun i => bit (u i ⊆ w i)) :=
  (Cover.Shown.equal (Cover.Shown.union hu hw) hw).congr fun _ =>
    congrArg bit (propext Finset.union_eq_right)

theorem strict (u w : ∀ i, Finset (p i).X)
    (hu : Cover.Shown Γ (fun i => board (p i)) u)
    (hw : Cover.Shown Γ (fun i => board (p i)) w) :
    Num Γ (fun i => bit (u i ⊂ w i)) :=
  (bit_and (subset p u w hu hw) (bit_not (subset p w u hw hu))).congr fun _ =>
    congrArg bit (propext Finset.ssubset_def.symm)

variable (t : ∀ i, Forest.Tree (p i).X) (u : ∀ i, Finset (p i).X)

theorem childBit (h : Word Γ (fun i => encode (p i) (t i)))
    (hu : Cover.Shown Γ (fun i => board (p i)) u)
    (v : ∀ i, Finset (p i).X) (hv : Cover.Shown Γ (fun i => board (p i)) v) :
    Num Γ (fun i => bit (v i ∈ (t i).children (u i))) := by
  let l := fun i => nodes (p i) (t i)
  let n := fun i => (l i).length
  let q := fun z : Σ i, Fin (n i) => p z.1
  let w := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have listed := read p t h
  have hw := Archive.Visible.entries listed
  have a := subset q (fun z => v z.1) w (hv.liftFin n) hw
  have b := strict q w (fun z => u z.1) hw (hu.liftFin n)
  have d := subset q w (fun z => v z.1) hw (hv.liftFin n)
  have test := every (l := l) (p := fun i y => v i ⊆ y → y ⊂ u i → y ⊆ v i)
    (Archive.Visible.count listed) (implies a (implies b d))
  apply (bit_and (contains p t h v hv) (bit_and (strict p v u hv hu) test)).congr
  intro i
  simp only [Forest.Tree.child,l,member]

theorem children (h : Word Γ (fun i => encode (p i) (t i)))
    (hu : Cover.Shown Γ (fun i => board (p i)) u) :
    Cover.Roster Γ (fun i => board (p i)) (fun i => TreeOrder.children (p i) (t i) (u i)) := by
  let n := fun i => (nodes (p i) (t i)).length
  have listed := read p t h
  have test := childBit (fun z : Σ i, Fin (n i) => p z.1) (fun z => t z.1)
    (fun z => u z.1) (h.liftFin n) (hu.liftFin n)
    (fun z => (nodes (p z.1) (t z.1)).get z.2) (Archive.Visible.entries listed)
  exact Archive.Visible.filter listed (fun i v => decide (v ∈ (t i).children (u i)))
    (test.congr fun _ => by simp only [decide_eq_true_eq])

theorem index (h : Cover.Roster Γ (fun i => board (p i))
    (fun i => TreeOrder.children (p i) (t i) (u i)))
    (v : ∀ i, (t i).children (u i))
    (hv : Cover.Shown Γ (fun i => board (p i)) (fun i => (v i).val)) :
    Num Γ (fun i => (TreeOrder.labels (p i) (t i) (u i) (v i)).val) := by
  let e := fun i => TreeOrder.labels (p i) (t i) (u i)
  let l := fun i => TreeOrder.children (p i) (t i) (u i)
  let n := fun i => (l i).length
  have test := Cover.Shown.equal (Γ := Γ.bindFin n) (A := fun z => board (p z.1))
    (I := fun z => (l z.1).get z.2) (J := fun z => (v z.1).val)
    (Archive.Visible.entries h) (hv.liftFin n)
  refine firstFin (p := fun i j => ((e i).symm j).val = (v i).val)
    (Archive.Visible.count h) test (fun i => e i (v i)) ?_ ?_
  · exact fun i => congrArg Subtype.val ((e i).symm_apply_apply _)
  intro i j hj eq
  exact hj.ne (congrArg Fin.val ((e i).symm_apply_eq.mp (Subtype.ext eq)))

end GI.RAM.Auxiliary.SingleExponential.Adaptive.TreeWire
