module

public import GIReduce.Abelian.Types.Ordinary.Ports

@[expose] public section

/-!
# Substitution for an actual principal controller

The table is a local fragment with no recursive addresses. The three
other cases each visit a single child on the certified portion of
the realized trace. Invalid histories are included in the price bound.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

variable {c : Rules} {r : Rates} (H : Matching.Support c r Available.extent j)
    (T : Tables.Reduction r d)

open GI.Tasks GI.Faithful.Ordinary.Frame

universe n i

variable {u : Internal d} {R : Ordinary.Frame u} {C : Rules}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {z : 𝔅.Node}
    (L : R.Bridge F C c) (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)

variable (A : q.LinearPorts F hu ha 𝔅 z) (ht : T.Correct) (hp : T.Priced)

def linearSeries : GI.Tasks.Branch.Series go (q.MarkReply F hu ha) where
  good := q.markGood F hu ha
  guard := q.markGuard F hu ha he
  mass := q.markMass F hu ha
  work := q.markPrice F hu ha ((Available.work r).eval (Scales.mk d).F j.measure)
  calls := q.markPrice F hu ha ((Available.calls r).eval (Scales.mk d).P j.measure)
  part
    | (.compare a x y,b) => q.comparePart F hu ha he go A r a x y b
    | (.probe a,b) => q.probePart F hu ha he go A r a b
    | (.table I,b) => q.tablePart F hu ha he H T L go ht hp I b
    | (.preliminary y,b) => q.preliminaryPart F hu ha he go A r b y

theorem series_short (f : R.ShortAnswers C) (I : q.LinearTable F) :
    Compact F.degree ((q.linearSeries F hu ha he H T L go A ht hp).answer f (.table I,none)) := by
  change Compact F.degree ((L.lift (q.linearTable F he H T I)).run f)
  rw [L.run]
  exact q.linearTable_short F he H T I _

variable (x : q.leaf.frame.V) (hx : q.leaf.job.origin = some x)

def linearController (guard : Prop) :
    GI.Tasks.Branch.Fragment go q.Reply q.Good guard 0
      (Nat.clog 2 (Nat.card q.leaf.frame.V))
      ((Available.work r).eval (Scales.mk d).F j.measure)
      ((Available.calls r).eval (Scales.mk d).P j.measure) := by
  let S := q.linearSeries F hu ha he H T L go A ht hp
  refine S.compose (q.runStamped F hu ha he x) ?_ ?_ ?_ ?_ ?_
  · exact fun f _ => q.stamped_guards F hu ha he x (S.answer f)
      (q.series_short F hu ha he H T L go A ht hp f)
  · exact fun f _ => q.stamped_correct F hu ha he x (S.answer f) hx
  · intro f _
    rw [q.stamped_local,Nat.zero_add]
    exact q.stamped_price F hu ha he x (S.answer f) _
  · exact fun f _ => q.stamped_price F hu ha he x (S.answer f) _
  · exact fun f _ => q.stamped_fourth F hu ha he x (S.answer f)

end GI.Faithful.Ordinary.Elementary.Task
