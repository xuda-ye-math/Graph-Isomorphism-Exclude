module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Task

@[expose] public section

/-!
# Refining a tuple, a set of points or a set of clusters

Every nonterminal state immediately produces two smaller children.
A point cut is lifted through a subset stabilizer on the point action.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

namespace Parcel

variable {F : FrameInfo} (x : Parcel F)

def fixedCut (hs : 2 ≤ x.A.card) := Cut.half (order F.n) hs

def fixedFork (hm : x.M ≤ F.ρ.atPoints x.A) (hs : 2 ≤ x.A.card)
    (tag : Bits) : Tree.Choice WorkItem :=
  let b := x.fixedCut hs
  let hn := hm.trans (F.ρ.atPoints_anti b.sub)
  let hb := preserves_of_fixed hn
  let hl := hm.trans (F.ρ.atPoints_anti (Finset.sdiff_subset (t := b.part)))
  let hr : middle F.ρ b.part x.M x.T ≤ F.ρ.atPoints b.part := sup_le inf_le_right hn
  .fork (tag ++ x.groupTag b) (.held (x.low b hb) hl) (.held (x.high b hb) hr)

def clusterFork (hs : 2 ≤ x.occupied.card) : Tree.Choice WorkItem :=
  let j := x.clusterCut hs
  let b := j.lift F.P
  let y := x.clusterPart hs
  let hb := j.stable_lift F.P x.z.domain.stable
  .fork (x.refineTag (x.clusterCap hs) ++ y.groupTag b)
    (.active (y.low b hb)) (.active (y.high b hb))

def localFork (hs : x.occupied.card ≤ 1) (ha : 2 ≤ x.A.card) (ht : ¬x.A.card ≤ F.threshold) :
    Tree.Choice WorkItem :=
  (x.localPart hs ht).fixedFork (x.locked hs ht) ha (x.refineTag (x.tupleCap hs ht))

theorem pointCap (ha : 2 ≤ x.A.card) :
    Capped x.z.actors (Subset.action F.ρ) (x.fixedCut ha).part (2 ^ x.A.card) :=
  x.z.domain.stable.capped x.z.actors (x.fixedCut ha).sub

theorem pointLimit (hs : x.occupied.card ≤ 1) (ht : x.A.card ≤ F.threshold) :
    2 ^ x.A.card ≤ F.U :=
  (Nat.pow_le_pow_right (by decide) (Rule.small F.mode x.ha x.sub hs ht)).trans F.tuples

def pointPart (ha : 2 ≤ x.A.card) :=
  x.stabilize (x.pointCap ha)
    (preserves_of_fixed (inf_le_right.trans (F.ρ.atPoints_anti (x.fixedCut ha).sub)))

def pointFork (ha : 2 ≤ x.A.card) : Tree.Choice WorkItem :=
  let b := x.fixedCut ha
  let y := x.pointPart ha
  let hb : Preserves F.ρ y.M b.part := inf_le_right
  .fork (x.refineTag (x.pointCap ha) ++ y.groupTag b)
    (.active (y.low b hb)) (.active (y.high b hb))

end Parcel

namespace WorkItem

def branch (j : WorkItem) : Tree.Choice WorkItem :=
  if hs : j.part.A.card = 1 then .leaf
  else
    let ha := show 2 ≤ j.part.A.card by have := j.part.ha; omega
    if hf : j.fixed then j.part.fixedFork (j.lock hf) ha []
    else if hc : j.part.occupied.card ≤ 1 then
      if ht : j.part.A.card ≤ j.base.threshold then j.part.pointFork ha
      else j.part.localFork hc ha ht
    else j.part.clusterFork (Nat.lt_of_not_ge hc)

def system : Tree.System WorkItem :=
  ⟨key,answer,size,weight,fun j => j.base.room,branch⟩

end WorkItem


end GI.Quartic.TableRAM.Primitive.Labelled.Plan

