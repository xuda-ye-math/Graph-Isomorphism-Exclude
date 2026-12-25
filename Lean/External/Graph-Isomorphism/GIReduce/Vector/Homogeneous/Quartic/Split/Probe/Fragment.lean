module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Size
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Children

@[expose] public section

/-!
# A single split probe at a smaller vector address

The child retains the visible point domain and enters recursion with
the smaller simple dimension. Its identity pair needs one visit, no
top requests, and no further equation ticket. The enclosing controller
accounts separately for local preprocessing and decoding.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Vector.Homogeneous

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {I : Type} [Fintype I] [DecidableEq I]
    (inc : (vectors R t e).Inclusion X)
    (models : GI.CFSG.Factors) (est : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget t e)
    (A : Relative N u w v) (S : Split.System A.linear A.top.ker I)
    (hn : N.Bounds (vectorSize t j)) (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (many : 2 ≤ Fintype.card I) (o : I)

def probeFragment :
    Branch.Fragment go (A.Relations S o) (Relative.Relations.Good A S o) True
      (A.child S o).profile.mass 0 0 0 := by
  let B := A.child S o
  have step := A.child_probe_edge models est S o (a := Mixed.factor d e) many
  have hm : B.probeInput.profile.mass ≤ 2 * R.maxLog := (A.child_drop S o many).le.trans localMass
  let port := vectorPort inc z B.probeFrame B.probeInput
    (A.child_probe_bounds models est price path S o hn) (A.child_probe_roots S o hn)
    (path.extend step) hm B.probePair (by rw [hl]; exact step.step)
  let piece := port.fragment go True 0 0 0
  exact {
    body := piece.body.bind fun a => .done (A.probeRelations S o a)
    visits := piece.visits
    valid := by
      intro f h hf hr
      rw [Query.run_bind,Query.run]
      unfold ValidShort at hf
      simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
      exact A.probeRelations_good S o _ (piece.valid f h hf hr)
    localCost := by
      intro f h
      rw [Query.localCost_bind,Query.localCost,add_zero]
      exact piece.localCost f h
    requests := by
      intro f h
      rw [Query.requests_bind,Query.requests,List.append_nil]
      exact piece.requests f h
    fourth := piece.fourth
  }

theorem probe_visits_eq (f : R.ShortAnswers t.rules) :
    ((probeFragment inc models est price A S hn path localMass z go hl many o).visits f).length = 1 :=
  rfl

theorem probe_visits (f : R.ShortAnswers t.rules) :
    ((probeFragment inc models est price A S hn path localMass z go hl many o).visits f).length ≤ 1 :=
  le_rfl

end GI.Faithful.Ordinary.Frame.Quartic
