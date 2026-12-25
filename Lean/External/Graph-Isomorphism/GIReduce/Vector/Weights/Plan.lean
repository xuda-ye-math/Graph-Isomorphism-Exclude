module

public import GIReduce.Vector.Weights.Classes

@[expose] public section

/-!
# Data carried by a weighted vector recursion

The hierarchy, its group and the scale are fixed once. The subgroup
in the track is used for the proof. Selection uses the embedding
alone. The hypotheses on the local groups are inherited by restriction.
-/

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

structure Plan (ι : Type v) (t : ℕ) where
  s : Scales
  D : ℕ
  H : Type
  [groupH : Group H]
  [finiteH : Finite H]
  Z : Type
  [decZ : DecidableEq Z]
  ρ : RightAction H Z
  A : Selection.Family ρ s.d D
  e : ι → ℕ
  hd : 5 ≤ s.d
  size : D ≤ s.d^10
  depth : D ≤ 2^t
  positive : 0 < t
  scale : t ≤ 100000*s.r^2

attribute [instance] Plan.groupH Plan.finiteH Plan.decZ

structure State (G P : Type) (F : Type w) [Group G] [Field F] (W : Plan ι t) [DecidableEq ι] where
  N : Node.{u} G ι P F t
  T : Track W.ρ N.positions
  size : N.degree ≤ W.D
  widths : N.Widths W.e

variable (N : Node.{u} G ι P F t) (s : Scales) (e : ι → ℕ)
  (hd : 5 ≤ s.d) (hs : Sizes s.d N.initialGroup) (hD : N.degree ≤ s.d^10)
  (hp : N.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)

def makePlan : Plan ι t where
  s := s
  D := N.degree
  H := N.initialGroup
  Z := N.X
  ρ := N.initialAction
  A := N.hierarchy hd hs
  e := e
  hd := hd
  size := hD
  depth := hp
  positive := ht
  scale := ht'

def start (he : N.Widths e) : State.{u} G P F (makePlan N s e hd hs hD hp ht ht') :=
  ⟨N,N.start,le_rfl,he⟩

end GI.Position.Batches.Mixed.Vector
