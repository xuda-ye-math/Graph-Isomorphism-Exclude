module

public import GIMachine.First.Quartic.LabelScheme.Prepare
public import GIMachine.First.Quartic.LabelScheme.Execute
public import GIReduce.Table.Label.Solve

@[expose] public section

/-!
# Semantic states of listed label construction

All descendants share the scope and action tables. The ambient proof
budget W need not be part of a wire. U is the supplied search bound
and k bounds the generator counts throughout the construction.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open First.Labels

structure Basis where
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
  ho : ∀ j, Nat.card (P.children j).action.toPerm.range ≤ 2 ^ u
  clusters : 2 ^ m ≤ U
  tuples : 2 ^ u ≤ U
  search : U ≤ k
  compressed : s ^ 2 ≤ k

attribute [instance] Basis.outer Basis.inner

namespace Basis

variable (F : Basis)

def shared := Restriction.shared F.S.base F.P
def wire := Codec.nat.put F.U ++ F.shared

def room := 32 * (F.shared.length + F.U + F.n + 1 + F.n * F.n + Atom.Probe.space F.s F.k)

end Basis

structure Piece (F : Basis) where
  A : Finset (Fin F.n)
  M : Subgroup F.H
  K : Subgroup F.H
  T : Subgroup F.H
  z : Label.Input F.ρ A M K T
  ha : 1 ≤ A.card
  actors : z.actors.gens.length ≤ F.k
  common : z.common.gens.length ≤ F.k

variable {F : Basis}

namespace Piece

variable (x : Piece F)

def occupied := x.A.image F.P.parent

def data := pair (roster x.A) (Restriction.names F.S.base x.z)
def wire (fixed : Bool) := Codec.nat.put (if fixed then 1 else 0) ++ pair F.wire x.data

def fixedPlan (hm : x.M ≤ F.ρ.atPoints x.A) := (x.z.fixed F.S F.P F.h x.ha hm).plan

def clusterPlan :=
  (x.z.clustersOn F.S F.P F.h (B := Finset.univ)
    (fun y hy _ => Label.Input.localListed F.S F.P F.h F.hu F.ho y hy) x.ha
    (Finset.subset_univ _)).plan

def low (b : Cut x.A) (hb : Preserves F.ρ x.M b.part) : Piece F :=
  ⟨x.A \ b.part,_,_,_,x.z.low F.S hb,b.last,x.actors,
    (x.z.common.restrict_length F.S F.ρ b.part).trans F.compressed⟩

def high (b : Cut x.A) (hb : Preserves F.ρ x.M b.part) : Piece F :=
  ⟨b.part,_,_,_,x.z.high F.S hb,b.first,
    (x.z.common.intermediate_length F.S F.ρ b.part x.z.actors).trans F.compressed,x.common⟩

def groupTag (b : Cut x.A) :=
  Codec.nat.put 1 ++ frame
    (Restriction.groupData F.S.base (x.z.common.intermediate F.S F.ρ b.part x.z.actors))

variable {X : Type} [DecidableEq X] {τ : RightAction F.H X} {v : X} {c : ℕ}

def stabilize (hc : Capped x.z.actors τ v c) (ht : x.T ⊓ F.ρ.atPoints x.A ≤ τ.stabilizer v) :
    Piece F :=
  ⟨x.A,_,_,_,x.z.stabilize F.S hc ht,x.ha,(hc.stabilize_length F.S).trans F.compressed,x.common⟩

def refineTag (hc : Capped x.z.actors τ v c) :=
  let e := x.z.refinement F.S hc
  if 2 ≤ e.reps.length then Codec.nat.put 2 ++ frame (Restriction.refineData F.S.base e)
  else []

theorem tupleCap (hs : x.occupied.card ≤ 1) :
    Capped x.z.actors (tuple F.ρ x.A) Subtype.val (2 ^ F.u) := by
  obtain ⟨j,hj⟩ := inside_one F.P x.ha hs
  exact x.z.domain.stable.tuple_cap F.P x.z.actors x.ha hj (F.ho j)

def localPart (hs : x.occupied.card ≤ 1) :=
  x.stabilize (x.tupleCap hs) (by rw [tuple_fixed]; exact inf_le_right)

theorem locked (hs : x.occupied.card ≤ 1) :
    (x.localPart hs).M ≤ F.ρ.atPoints (x.localPart hs).A := by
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

end Piece

structure Job where
  base : Basis
  part : Piece base
  fixed : Bool
  lock : fixed = true → part.M ≤ base.ρ.atPoints part.A

namespace Job

def active (x : Piece F) : Job := ⟨F,x,false,by simp⟩

def held (x : Piece F) (h : x.M ≤ F.ρ.atPoints x.A) : Job := ⟨F,x,true,fun _ => h⟩

variable (j : Job)

def key := j.part.wire j.fixed
def size := j.part.A.card
def weight := j.part.A.card ^ 2 * j.part.occupied.card ^ 2

def answer :=
  if h : j.fixed then profile j.base.S.base (j.part.fixedPlan (j.lock h))
  else profile j.base.S.base j.part.clusterPlan

end Job

end GI.RAM.First.Quartic.LabelScheme
