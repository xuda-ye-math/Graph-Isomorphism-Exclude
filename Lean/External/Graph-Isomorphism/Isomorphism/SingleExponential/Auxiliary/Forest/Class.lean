module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Top

@[expose] public section

/-!
# Computing aligned classes and their sizes

A top vertex belongs to the selected class exactly when some pair of
children has the same stabilizer. The total area divided by the common
arity gives the width used in the narrowness test.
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

theorem member (w : ∀ i, Finset (q i).X) (hw : Cover.Shown Γ (fun i => board (q i)) w) :
    Num Γ (fun i => bit (w i ∈ (R i).members (u i))) := by
  let l := fun i => TreeOrder.children (q i) (Forest.tree (x i)) (u i).val
  let r := fun i => TreeOrder.children (q i) (Forest.tree (x i)) (w i)
  let n := fun i => (l i).length
  let a := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let m := fun z : Σ i, Fin (n i) => (r z.1).length
  have left := children q _ _ v.forest hu
  have right := children q _ _ v.forest hw
  have t := ((v.liftFin n).liftFin m).paired (fun z => a z.1)
    (fun z => (r z.1.1).get z.2) ((Archive.Visible.entries left).liftFin m)
    (Archive.Visible.entries (Archive.Visible.liftFin right n))
  have f := someEntry (l := fun z : Σ i, Fin (n i) => r z.1)
    (p := fun z b => Forest.Tree.Crown.Paired (Forest.group (x z.1)) (a z) b)
    ((Archive.Visible.count right).liftFin n) t
  have g := someEntry (l := l) (p := fun i c =>
    ∃ b ∈ r i, Forest.Tree.Crown.Paired (Forest.group (x i)) c b)
    (Archive.Visible.count left) f
  exact (bit_and (v.top w hw) g).congr fun i => congrArg bit
    (propext (Forest.member_iff (R i) (u i) (w i)).symm)

theorem members : Family Γ q (fun i => (R i).members (u i)) := by
  let n := fun i => (Forest.allMasks (q i)).length
  exact Family.make v.degree v.budget
    ((v.liftFin n).member (fun z => R z.1) (fun z => u z.1) (hu.liftFin n)
      (fun z => (Forest.allMasks (q z.1)).get z.2) (Archive.Visible.entries v.masks))

theorem area : Cover.Shown Γ (fun i => board (q i)) (fun i => (R i).area (u i)) :=
  Family.union (v.members R u hu) v.degree

theorem arity : Num Γ (fun i => ((Forest.tree (x i)).children (u i).val).card) :=
  (Archive.Visible.count (children q _ _ v.forest hu)).congr fun _ => TreeOrder.arity _ _ _

theorem thickness : Num Γ (fun i => (R i).thickness (u i)) := by
  apply (Atom.Prime.divide (Cover.Shown.card (v.area R u hu)) (v.arity u hu)).congr
  intro i
  have := ((R i).large (u i)).1
  rw [(R i).size_area,Nat.mul_div_cancel_left _ (by omega)]

theorem thin : Num Γ (fun i => bit ((R i).Thin (u i))) := by
  have t := v.thickness R u hu
  apply (bit_not (ForestRAM.le (v.arity u hu) (t.mul t))).congr
  intro i
  rw [not_le,Forest.Tree.Crown.Thin,pow_two]

theorem small : Num Γ (fun i => bit (12 * ((R i).area (u i)).card ≤ (q i).degree)) :=
  ForestRAM.le ((Num.const _ 12).mul (Cover.Shown.card (v.area R u hu))) v.degree

end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM.Input
