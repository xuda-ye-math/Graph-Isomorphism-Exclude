module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Recorded
public import GIReduce.Abelian.Types.Ordinary.Raised

@[expose] public section

/-!
# Replaying the principal chart from one actual child

The saved denominator equals a postprocessed child reply for every
stream. Its validity uses only the correctness of this particular child.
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

open GI.Bound GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

attribute [local instance] typeFintype typeDecidable

open GI.Tables GI.Tasks GI.Faithful.Ordinary.Frame

variable {c : Rules} {r : Rates} (H : Matching.Support c r Available.extent j)
    (T : Tables.Reduction r d)

universe n i

variable {u : Internal d} {R : Ordinary.Frame u} {C : Rules}
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {z : 𝔅.Node}
    {p : Monomial} {e : ℕ} (scope : R.Raised F p e)
    (permit : RulesWithin u (Raised.TopService.budget c p e) C)
    (go : 𝔅.Calls (fun p : R.Request C => p.val.Reply) z)
    (A : q.LinearPorts F hu ha 𝔅 z) (ht : T.Correct) (hp : T.Priced)
    (x : q.leaf.frame.V) (f : R.ShortAnswers C)
    (b : Tables.Answer (q.Γ F)) (y : q.PrincipalRequest F hu ha)
    (seen : (.preliminary y,b) ∈ (q.runStamped F hu ha he x).requests
      ((q.raisedSeries F hu ha he H T scope permit go A ht hp).answer f))

include seen

theorem callback_value :
    b = Linked.Input.clip (q.linearCounts F hu ha).cover
      (cast (A.probe (q.principalAnchor F)).result
        ((go (A.probe (q.principalAnchor F)).child).run f)) := by
  rw [(q.stamped_suffix F hu ha he x _ b y seen).2]
  change ((go (A.probe (q.principalAnchor F)).child).bind fun w => .done
    (Linked.Input.clip (q.linearCounts F hu ha).cover
      (cast (A.probe (q.principalAnchor F)).result w))).run f = _
  rw [Query.run_bind,Query.run]

theorem callback_probe
    (valid : 𝔅.Good (𝔅.next z (A.probe (q.principalAnchor F)).child)
      ((go (A.probe (q.principalAnchor F)).child).run f)) :
    q.ProbeGood F hu ha b := by
  have h := (A.probe (q.principalAnchor F)).sound _ valid
  rw [q.callback_value F hu ha he H T scope permit go A ht hp x f b y seen, Linked.Input.clip_eq _ h.2]
  exact h.1

theorem callback_suffix :
    ∃ (h : q.LinearFits F hu ha y) (before : List (𝔅.Child z)),
      (q.raisedSeries F hu ha he H T scope permit go A ht hp).visits
        (q.runStamped F hu ha he x) f = before ++
          [(A.probe (q.principalAnchor F)).child, (A.preliminary b y h).child] := by
  let S := q.raisedSeries F hu ha he H T scope permit go A ht hp
  have h : q.LinearFits F hu ha y :=
    q.stamped_guards F hu ha he x (S.answer f)
      (q.raisedSeries_short F hu ha he H T scope permit go A ht hp f) _ seen
  obtain ⟨before,I,htrace⟩ := (q.stamped_suffix F hu ha he x _ b y seen).1
  refine ⟨h,before.flatMap (fun i => (S.part i).visits f),?_⟩
  rw [GI.Tasks.Branch.Series.visits,GI.Tasks.Branch.Series.trace,htrace,List.flatMap_append]
  apply congrArg (fun l : List (𝔅.Child z) => before.flatMap (fun i => (S.part i).visits f) ++ l)
  change (A.probe (q.principalAnchor F)).child ::
    ((q.preliminaryPart F hu ha he go A r b y).visits f ++ []) = _
  simp only [preliminaryPart]
  erw [dite_eq_left h]
  rfl

end GI.Faithful.Ordinary.Elementary.Task
