module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Meeting.Stages
public import GIReduce.Bound.Height.AlignedTables.Actual

@[expose] public section

/-!
# Using the recovered common answer in the aligned intersection

Only the selected rows of the second side are needed for this
request. The numerical and recursive bounds require containment
in that side's independent cover. The stronger projection and
agreement hypotheses are used only for correct answers.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d a e : ℕ} {j u v : Internal d} {F : Frame j} {H : Frame u} {R : Frame v}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun z : R.Request c => z.val.Reply) y)

namespace RowSource

variable (x : F.RowSource) (models : GI.CFSG.Factors)
    (outer : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (h : x.Contains true)
    (A : (x.presented true).Side) (ha : x.Aligned true A)
    (C : (x.presented true).Common) (hi : C.Inside A)
    (U V : GeneratorCoset C.group)
    (ord : ExceptionalOrder.{0} d a) (entry : H.Entry F)
    (scope : R.Raised F p e) (grant : Raised.Grant a p e r c v)
    (hd : 5 ≤ d) (send : H.Sends D y a) (fee : ℕ)

def aligned_call :
    Branch.Fragment go (Answer C.group)
      (fun z => values z = (x.commonCuts models outer h A ha C).mergedSet U V)
      True (20480*F.activeMass true) 0
      ((Stage.exitWork a r.operation).eval (Scales.mk d).F j.measure + fee) 1 :=
  x.meeting go C (x.commonCuts models outer h A ha C) U V ord models h
    (x.common_cheap models outer h A ha C hi) entry scope grant hd send fee

theorem aligned_correct (hc : hi.Covers (x.schedule models outer h A ha))
    (z : A.projection.hull) (Y : Set C.group)
    (hu : U.solutions = {g | g ∈ Y ∧ ∃ w ∈ hi.shifted (x.schedule models outer h A ha) z,
      (x.commonCuts models outer h A ha C).Agree g w})
    (hv : V.solutions = hi.shifted (x.schedule models outer h A ha) z)
    (f : R.ShortAnswers c) :
    let S := x.aligned_call go models outer h A ha C hi U V ord entry scope grant hd send fee
    ValidShort f S.body →
    (∀ q ∈ S.visits f, ValidShort f (go q) → D.Good (D.next y q) ((go q).run f)) →
    values (S.body.run f) = Y ∩ hi.shifted (x.schedule models outer h A ha) z := by
  intro S hf hr
  exact (S.valid f True.intro hf hr).trans
    ((x.common_profile models outer h A ha C hi hc z).merged Y U V hu hv)

end RowSource

end GI.Faithful.Ordinary.Frame
