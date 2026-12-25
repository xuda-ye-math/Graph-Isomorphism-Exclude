module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Class

@[expose] public section

/-!
# Reading individual aligned children and fibers

The first label test succeeds at the unique matching child. No
arbitrary numbering is required to recover the equivariant bijection.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM.Input

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme TreeWire

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)} (v : Input Γ x)
    (R : ∀ i, Forest.Crown (x i)) (u : ∀ i, Forest.Top (x i))
    (hu : Cover.Shown Γ (fun i => board (q i)) (fun i => (u i).val))
    (a : ∀ i, (Forest.tree (x i)).children (u i).val)
    (ha : Cover.Shown Γ (fun i => board (q i)) (fun i => (a i).val))

include v ha

theorem label (b : ∀ i, (R i).members (u i))
    (hb : Cover.Shown Γ (fun i => board (q i)) (fun i => (b i).val)) :
    Cover.Shown Γ (fun i => board (q i))
      (fun i => ((R i).labels (u i) (b i) (a i)).val) := by
  let l := fun i => TreeOrder.children (q i) (Forest.tree (x i)) (b i).val
  let n := fun i => (l i).length
  let e := fun i => TreeOrder.labels (q i) (Forest.tree (x i)) (b i).val
  let c := fun i => (R i).labels (u i) (b i) (a i)
  let j := fun i => e i (c i)
  have h := children q _ _ v.forest hb
  have t := (v.liftFin n).paired (fun z => (a z.1).val) (fun z => (l z.1).get z.2)
    (ha.liftFin n) (Archive.Visible.entries h)
  have ht : Num Γ (fun i => (j i).val) := by
    refine firstFin (p := fun i k => Forest.Tree.Crown.Paired (Forest.group (x i))
      (a i).val ((e i).symm k).val) (Archive.Visible.count h) t j ?_ ?_
    · intro i
      exact ((R i).unique (u i) (b i) (a i) _).mpr ((e i).symm_apply_apply _).symm
    intro i k hk hp
    have he := ((R i).unique (u i) (b i) (a i) ((e i).symm k)).mp hp
    exact hk.ne (congrArg Fin.val ((e i).eq_symm_apply.mp he).symm)
  apply (Archive.Visible.get h j ht).congr
  intro i
  exact congrArg (fun w => (board (q i)).code (Subtype.val w)) ((e i).symm_apply_apply (c i))

include hu

theorem tile : Cover.Shown Γ (fun i => board (q i)) (fun i => (R i).tile (u i) (a i)) := by
  let l := fun i => Forest.Order.entries (q i) ((R i).members (u i))
  let n := fun i => (l i).length
  have h := Family.typed (v.members R u hu)
  have t := (v.liftFin n).label (fun z => R z.1) (fun z => u z.1) (fun z => a z.1)
    (ha.liftFin n) (fun z => (l z.1).get z.2) (Archive.Visible.entries h)
  apply collect q (fun i => (Finset.univ : Finset ((R i).members (u i))))
    (fun i b => ((R i).labels (u i) b (a i)).val) v.degree l _
    (fun _ b => iff_of_true (Forest.Order.full _ _ b) (Finset.mem_univ _))
  exact Archive.visible (Archive.Visible.count h) t

end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM.Input
