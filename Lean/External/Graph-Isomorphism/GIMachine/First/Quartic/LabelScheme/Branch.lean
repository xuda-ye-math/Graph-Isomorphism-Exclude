module

public import GIMachine.First.Quartic.LabelScheme.Job

@[expose] public section

/-!
# One expansion of the subgroup plan

A tuple refinement is immediately followed by its first fixed split.
A cluster refinement is immediately followed by its lifted split.
In both cases the refinement contributes no bytes when its index is one.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label

namespace Piece

variable {F : Basis} (x : Piece F)

def fixedCut (hs : 2 ≤ x.A.card) := Cut.half (order F.n) hs

def fixedFork (hm : x.M ≤ F.ρ.atPoints x.A) (hs : 2 ≤ x.A.card)
    (tag : Bits) : Tree.Choice Job :=
  let b := x.fixedCut hs
  let hn := hm.trans (F.ρ.atPoints_anti b.sub)
  let hb := preserves_of_fixed hn
  let hl := hm.trans (F.ρ.atPoints_anti (Finset.sdiff_subset (t := b.part)))
  let hr : middle F.ρ b.part x.M x.T ≤ F.ρ.atPoints b.part := sup_le inf_le_right hn
  .fork (tag ++ x.groupTag b) (.held (x.low b hb) hl) (.held (x.high b hb) hr)

def clusterFork (hs : 2 ≤ x.occupied.card) : Tree.Choice Job :=
  let j := x.clusterCut hs
  let b := j.lift F.P
  let y := x.clusterPart hs
  let hb := j.stable_lift F.P x.z.domain.stable
  .fork (x.refineTag (x.clusterCap hs) ++ y.groupTag b)
    (.active (y.low b hb)) (.active (y.high b hb))

def localFork (hs : x.occupied.card ≤ 1) (ha : 2 ≤ x.A.card) : Tree.Choice Job :=
  (x.localPart hs).fixedFork (x.locked hs) ha (x.refineTag (x.tupleCap hs))

end Piece

namespace Job

def branch (j : Job) : Tree.Choice Job :=
  if hs : j.part.A.card = 1 then .leaf
  else
    let ha := show 2 ≤ j.part.A.card by have := j.part.ha; omega
    if hf : j.fixed then j.part.fixedFork (j.lock hf) ha []
    else if hc : j.part.occupied.card ≤ 1 then j.part.localFork hc ha
    else j.part.clusterFork (Nat.lt_of_not_ge hc)

def system : Tree.System Job :=
  ⟨key,answer,size,weight,fun j => j.base.room,branch⟩

end Job

end GI.RAM.First.Quartic.LabelScheme
