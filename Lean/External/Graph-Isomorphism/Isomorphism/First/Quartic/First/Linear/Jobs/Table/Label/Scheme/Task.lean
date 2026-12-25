module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Choice

@[expose] public section

/-!
# Work items for a label profile

The root active set and its policy stay fixed. All changing sets are
subsets of that root. The threshold and search cap suffice to run the
local decision without reading the proof budget.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

structure FrameInfo where
  G : Type
  H : Type
  [outer : Group G]
  [inner : Group H]
  s : ℕ
  d : ℕ
  n : ℕ
  m : ℕ
  u : ℕ
  W : ℕ
  U : ℕ
  k : ℕ
  R : Numbered d s G
  S : Scope R H
  ρ : RightAction H (Fin n)
  σ : RightAction H (Fin m)
  P : Layer ρ σ
  h : Limits P s d W
  hu : 2 ^ u ≤ W
  root : Finset (Fin n)
  mode : Active P root d u
  clusters : 2 ^ m ≤ U
  tuples : 2 ^ u ≤ U
  search : U ≤ k
  compressed : s ^ 2 ≤ k

attribute [instance] FrameInfo.outer FrameInfo.inner

namespace FrameInfo

variable (F : FrameInfo)

def shared := Restriction.shared F.S.base F.P
def threshold := Rule.threshold F.mode
def wire := Codec.nat.put F.threshold ++ (Codec.nat.put F.U ++ F.shared)

def room := 32 * (F.shared.length + F.threshold + F.U + F.n + 1 + F.n * F.n + Atom.Probe.space F.s F.k)

end FrameInfo

structure Parcel (F : FrameInfo) where
  A : Finset (Fin F.n)
  M : Subgroup F.H
  K : Subgroup F.H
  T : Subgroup F.H
  z : Label.Input F.ρ A M K T
  ha : 1 ≤ A.card
  sub : A ⊆ F.root
  actors : z.actors.gens.length ≤ F.k
  common : z.common.gens.length ≤ F.k

variable {F : FrameInfo}

namespace Parcel

variable (x : Parcel F)

def occupied := x.A.image F.P.parent

def data := pair (roster x.A) (Restriction.names F.S.base x.z)
def wire (fixed : Bool) := Codec.nat.put (if fixed then 1 else 0) ++ pair F.wire x.data

def fixedPlan (hm : x.M ≤ F.ρ.atPoints x.A) := (x.z.fixed F.S F.P F.h x.ha hm).plan

def clusterPlan :=
  (x.z.clustersOn F.S F.P F.h (Rule.atCluster F.mode F.S F.h F.hu) x.ha x.sub).plan

def low (b : Cut x.A) (hb : Preserves F.ρ x.M b.part) : Parcel F :=
  ⟨x.A \ b.part,_,_,_,x.z.low F.S hb,b.last,Finset.Subset.trans Finset.sdiff_subset x.sub,x.actors,
    (x.z.common.restrict_length F.S F.ρ b.part).trans F.compressed⟩

def high (b : Cut x.A) (hb : Preserves F.ρ x.M b.part) : Parcel F :=
  ⟨b.part,_,_,_,x.z.high F.S hb,b.first,Finset.Subset.trans b.sub x.sub,
    (x.z.common.intermediate_length F.S F.ρ b.part x.z.actors).trans F.compressed,x.common⟩

def groupTag (b : Cut x.A) :=
  Codec.nat.put 1 ++ frame
    (Restriction.groupData F.S.base (x.z.common.intermediate F.S F.ρ b.part x.z.actors))

variable {X : Type} [DecidableEq X] {τ : RightAction F.H X} {v : X} {c : ℕ}

def stabilize (hc : Capped x.z.actors τ v c) (ht : x.T ⊓ F.ρ.atPoints x.A ≤ τ.stabilizer v) :
    Parcel F :=
  ⟨x.A,_,_,_,x.z.stabilize F.S hc ht,x.ha,x.sub,(hc.stabilize_length F.S).trans F.compressed,x.common⟩

def refineTag (hc : Capped x.z.actors τ v c) :=
  let e := x.z.refinement F.S hc
  if 2 ≤ e.reps.length then Codec.nat.put 2 ++ frame (Restriction.refineData F.S.base e)
  else []

theorem tupleCap (hs : x.occupied.card ≤ 1) (ht : ¬x.A.card ≤ F.threshold) :
    Capped x.z.actors (tuple F.ρ x.A) Subtype.val (2 ^ F.u) :=
  Rule.cap F.mode x.z x.ha x.sub hs ht

def localPart (hs : x.occupied.card ≤ 1) (ht : ¬x.A.card ≤ F.threshold) :=
  x.stabilize (x.tupleCap hs ht) (by rw [tuple_fixed]; exact inf_le_right)

theorem locked (hs : x.occupied.card ≤ 1) (ht : ¬x.A.card ≤ F.threshold) :
    (x.localPart hs ht).M ≤ F.ρ.atPoints (x.localPart hs ht).A := by
  change x.M ⊓ (tuple F.ρ x.A).stabilizer Subtype.val ≤ F.ρ.atPoints x.A
  rw [tuple_fixed]
  exact inf_le_right

def clusterCut (hs : 2 ≤ x.occupied.card) := Cut.half (order F.m) hs

theorem clusterCap (hs : 2 ≤ x.occupied.card) :
    Capped x.z.actors (Subset.action F.σ) (x.clusterCut hs).part (2 ^ x.occupied.card) :=
  (x.z.domain.stable.image F.P).capped x.z.actors (x.clusterCut hs).sub

def clusterPart (hs : 2 ≤ x.occupied.card) :=
  x.stabilize (x.clusterCap hs) (stabilizes_image F.P (x.clusterCut hs).sub)

theorem clusterCount : x.occupied.card ≤ F.m :=
  (Finset.card_le_univ _).trans (Fintype.card_fin _).le

theorem clusterLimit : 2 ^ x.occupied.card ≤ F.U :=
  (Nat.pow_le_pow_right (by decide) x.clusterCount).trans F.clusters

end Parcel

structure WorkItem where
  base : FrameInfo
  part : Parcel base
  fixed : Bool
  lock : fixed = true → part.M ≤ base.ρ.atPoints part.A

namespace WorkItem

def active (x : Parcel F) : WorkItem := ⟨F,x,false,by simp⟩

def held (x : Parcel F) (h : x.M ≤ F.ρ.atPoints x.A) : WorkItem := ⟨F,x,true,fun _ => h⟩

variable (j : WorkItem)

def key := j.part.wire j.fixed
def size := j.part.A.card
def weight := j.part.A.card ^ 2 * j.part.occupied.card ^ 2

def answer :=
  if h : j.fixed then profile j.base.S.base (j.part.fixedPlan (j.lock h))
  else profile j.base.S.base j.part.clusterPlan

end WorkItem


end GI.Quartic.TableRAM.Primitive.Labelled.Plan

