module

public import Isomorphism.LogSquared.LeafRAM.SlotUnits
public import GIMachine.Quartic.Affine.Scalars.Lifts
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Digits

@[expose] public section

/-! # Ambient lifts for the elementary abelian layers

For every remaining chief layer the dimension is recorded even when it is
one. On a nonscalar layer we write the quotient representatives followed
by the original child generators, together with their implementing maps.
Each map is expressed in the very same prime-field coordinates as the
nonabelian matrix units.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

namespace Root
open Module GI.RAM.First.Atom

variable (x : Root)

abbrev carrier := x.act.comp x.last.embed

abbrev otherWidth (j : x.chief.otherSlots) := x.chief.nativeDim j.val

abbrev allReps (j : x.chief.otherSlots) :=
  (x.chief.slotOrder j.val).map fun g => (x.chief.slotRep j.val g).val

abbrev allActions (j : x.chief.otherSlots) := x.allReps j ++ x.last.child.gens

def elementary (j : x.chief.otherSlots) :=
  Driver.frame ((Codec.permutation x.s).list.put ((x.allReps j).map x.carrier)) ++
    fields (List.ofFn fun r =>
      x.endRow (x.chief.implementation j.val ((x.allActions j).get r)))

def otherData (j : x.chief.otherSlots) :=
  header j.val.val (header (x.otherWidth j)
    (if 2 ≤ x.otherWidth j then x.elementary j else []))

def others := fields (List.ofFn fun r => x.otherData (x.chief.lineSlots.get r))

variable {z : α → Root} (h : Word Γ (fun i => (z i).packet))
    (j : ∀ i, (z i).chief.otherSlots)
    (hj : Num Γ (fun i => (j i).val.val))
    (ha : ∀ i, 2 ≤ (z i).otherWidth (j i))
include h hj ha

theorem repsRead : PermList Γ (fun i => ((z i).allReps (j i)).map (z i).carrier) := by
  let t := layers (z := z) h
  have lo := t.survey.level (fun i => (j i).val.castSucc) hj
  have hi := t.survey.level (fun i => (j i).val.succ) (hj.add (Num.const Γ 1))
  apply Word.congr (t.data.representatives t.view (fun i => (z i).chief) j ha lo hi)
  intro i
  dsimp only
  rw [allReps,List.map_map]
  rfl

theorem actRead (g : ∀ i, (z i).last.child.G)
    (hg : Scan.Table Γ (fun i => (z i).carrier (g i))) :
    Word Γ (fun i => (z i).endRow ((z i).chief.implementation (j i).val (g i))) := by
  let t := layers (z := z) h
  have lo := t.survey.level (fun i => (j i).val.castSucc) hj
  have hi := t.survey.level (fun i => (j i).val.succ) (hj.add (Num.const Γ 1))
  exact t.data.implementation t.view (fun i => (z i).chief)
    (fun i => (j i).val) lo hi ha g hg

theorem elementaryRead : Word Γ (fun i => (z i).elementary (j i)) := by
  let t := layers (z := z) h
  let l := fun i => (z i).allActions (j i)
  let n := fun i => (l i).length
  let f := fun i g => (z i).carrier g
  have reps := repsRead (z := z) h j hj ha
  have lst : PermList Γ (fun i => (l i).map (f i)) := by
    apply Word.congr (reps.append t.data.perms)
    intro i
    dsimp only [l,allActions]
    rw [List.map_append]
  have m := Probe.count (l := l) (f := f) lst
  have gs := Probe.entries (l := l) (f := f) lst t.data.degree
  refine (Fields.frame_word reps).append (Fields.tabulate (n := n)
    (f := fun i r => (z i).endRow ((z i).chief.implementation (j i).val ((l i).get r))) m ?_)
  exact actRead (z := fun v : Σ i, Fin (n i) => z v.1)
    (h.liftFin n) (fun v => j v.1) (hj.liftFin n) (fun v => ha v.1)
    (fun v => (l v.1).get v.2) gs

omit ha in
theorem otherRead : Word Γ (fun i => (z i).otherData (j i)) := by
  have hd := (layers (z := z) h).dimension (fun i => (j i).val) hj
  let P := fun i => 2 ≤ (z i).otherWidth (j i)
  have test : Num Γ (fun i => bit (P i)) := by
    apply ((Num.const Γ 2).iteLe hd (Num.const Γ 1) (Num.const Γ 0)).congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  apply hj.put.append
  apply hd.put.append
  apply cases_word (P := P) test
  · let f := @Subtype.val α P
    apply Word.congr (elementaryRead (z := fun i => z (f i))
      (h.reindex f) (fun i => j (f i)) (hj.reindex f) (fun i => i.2))
    intro i
    rw [ite_eq_left (show P i.1 from i.2)]
  apply Word.congr (Word.const _ [])
  intro i
  rw [ite_eq_right (show ¬ P i.1 from i.2)]

omit ha hj in
theorem othersRead : Word Γ (fun i => (z i).others) := by
  let n := fun i => (z i).chief.lineSlots.length
  let t := layers (z := z) h
  refine Fields.tabulate (n := n)
    (f := fun i r => (z i).otherData ((z i).chief.lineSlots.get r)) t.lineLength ?_
  exact otherRead (z := fun v : Σ i, Fin (n i) => z v.1) (h.liftFin n)
    (fun v => (z v.1).chief.lineSlots.get v.2)
    ((t.liftFin n).lineAt (j := Sigma.snd) (Num.finIndex Γ n))

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
