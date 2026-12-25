module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Select
public import GIReduce.Auxiliary.SingleExponential.Forest.Bisect
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Array

@[expose] public section

/-!
# Transporting the selected half into each class member

Read the first half of the reference child list once. Its union is
the set used by the subgroup test. Transporting the labels to a class
member and taking the union there yields its first new patch.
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

include v hu

theorem half : Archive.Visible Γ (fun i a => (board (q i)).code (Subtype.val a))
    (fun i => Forest.Half.list (u i)) := by
  let n := fun i => Forest.Half.length (u i)
  let f := fun i j => (board (q i)).code (Forest.Half.atIndex (u i) j).val
  have h := children q _ _ v.forest hu
  have c : Num Γ n := Atom.Prime.divide (Archive.Visible.count h) (Num.const _ 2)
  have t := Archive.Visible.get (Archive.Visible.liftFin h n)
    (fun z => Fin.castLE (Nat.div_le_self _ 2) z.2) (Num.finIndex Γ n)
  apply Word.congr (Archive.array (f := id) (xs := f) c t)
  intro i
  dsimp only
  rw [List.map_id,List.map_id,Forest.Half.list,List.map_ofFn]
  rfl

theorem halfMask : Cover.Shown Γ (fun i => board (q i))
    (fun i => Forest.Tree.join (Forest.Half.set (u i))) :=
  collect q (fun i => Forest.Half.set (u i)) (fun _ => Subtype.val) v.degree _
    (v.half u hu) (fun _ _ => List.mem_toFinset.symm)

theorem side (b : ∀ i, (R i).members (u i))
    (hb : Cover.Shown Γ (fun i => board (q i)) (fun i => (b i).val)) :
    Cover.Shown Γ (fun i => board (q i))
      (fun i => (R i).side (u i) (b i) (Forest.Half.set (u i))) := by
  let l := fun i => Forest.Half.list (u i)
  let n := fun i => (l i).length
  let f := fun i a => ((R i).labels (u i) (b i) a).val
  have h := v.half u hu
  have t := (v.liftFin n).label (fun z => R z.1) (fun z => u z.1) (fun z => (l z.1).get z.2)
    (Archive.Visible.entries h) (fun z => b z.1) (hb.liftFin n)
  have all := Archive.visible (l := l) (f := fun i a => (board (q i)).code (f i a))
    (Archive.Visible.count h) t
  apply Word.congr (collect q (fun i => Forest.Half.set (u i)) f v.degree l all
    (fun _ _ => List.mem_toFinset.symm))
  intro i
  apply congrArg (board (q i)).code
  exact Finset.ext fun _ => Finset.mem_biUnion.trans ((R i).mem_side (u i)).symm

end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM.Input
