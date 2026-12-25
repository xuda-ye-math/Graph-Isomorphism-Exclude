module

public import Isomorphism.First.Alternative.Promoted.Strategy
public import Isomorphism.First.Alternative.Promotion.Visible
public import Isomorphism.First.Alternative.Candidate.Dialogue

@[expose] public section

/-!
# The exact inner query after terminal promotion

The source algorithm need only return a reply in the promoted
group. Its request log is unchanged by pullback and its local cost
excludes the conversion fee. These two equalities are independent
of every hypothesis on the replies.
-/

namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.Faithful GI.Faithful.Ordinary Candidate

private theorem finish_eq {Q R α β : Type} {r : Q → Type} {u : R → Type}
    (base : Query r α) (resolve : ∀ i, Query u (r i)) (f : α → β)
    (fee : ℕ) (g : ∀ j, u j) :
    let q := (Query.charge fee (base.bind (fun a => .done (f a)))).substitute resolve
    let b := base.substitute resolve
    q.run g = f (b.run g) ∧ q.requests g = b.requests g ∧
      q.localCost g = fee + b.localCost g := by
  simp only [Query.run_substitute,Query.run,Query.run_bind,Query.requests_substitute,
    Query.requests,Query.requests_bind,List.append_nil,Query.localCost_substitute,
    Query.localCost,Query.localCost_bind,Nat.add_zero,Nat.add_assoc,true_and]

namespace Family

variable (B : Family) {d : ℕ} (hd : 5 ≤ d) {x : Faithful.Input d}
    (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)

def firstBody (hs : 1 ≤ x.degree) :
    Query (fun j : B.strategy.params.First x => j.val.Reply) t.promote.Reply :=
  ((B.solver d hd).expand _ t.frame (cut_exact t)).substitute
    (Ordinary.Solver.convert B.operation t hs)

def inner (hs : 1 ≤ x.degree) :
    Query (fun y : Proposal B.strategy.params x => y.val.Reply) t.promote.Reply :=
  (B.firstBody hd t hs).substitute ((B.strategy.services d hd).passes.second x)

variable (g : Replies B.strategy.params x)

theorem answer_good (hg : ∀ y : Proposal B.strategy.params x, y.val.Good (g y))
    (j : B.strategy.params.First x) :
    j.val.Good (Query.induced ((B.strategy.services d hd).passes.second x) g j) := by
  rw [Query.induced,TwoPass.second,Query.reindex_run]
  exact ((B.strategy.services d hd).passes_correct
    (B.strategy.serviceCorrect d hd)).trivialTop j.val _ (fun _ _ => hg _)

theorem inner_good (hg : ∀ y : Proposal B.strategy.params x, y.val.Good (g y)) :
    t.promote.Good ((B.inner hd t hs).run g) := by
  erw [inner,Query.run_substitute,firstBody,Query.run_substitute]
  apply B.solverCorrect d hd
  intro z _
  exact z.val.extract_good _ (B.answer_good hd g hg (asFirst t B.operation hs z))

variable (hx : 1 < x.degree) (hp : (Scales.mk d).P < x.degree+2)

theorem agreement :
    let t := B.pick.choose hd x hx
    let q := (B.strategy.services d hd).passes.stage.expand x hx hp
    let b := B.inner hd t hx.le
    q.run g = t.recover (b.run g) ∧ q.requests g = b.requests g ∧
      q.localCost g = t.conversionFee B.operation + b.localCost g :=
  finish_eq (B.firstBody hd (B.pick.choose hd x hx) hx.le)
    ((B.strategy.services d hd).passes.second x) (B.pick.choose hd x hx).recover
    ((B.pick.choose hd x hx).conversionFee B.operation) g

theorem same_packet (hg : ∀ y : Proposal B.strategy.params x, y.val.Good (g y)) :
    let t := B.pick.choose hd x hx
    let q := (B.strategy.services d hd).passes.stage.expand x hx hp
    x.encodeReply (q.run g) = t.promote.encodeReply ((B.inner hd t hx.le).run g) := by
  dsimp only
  rw [(B.agreement hd g hx hp).1]
  exact RAM.FrameTable.Promotion.recover_word _ _ (B.inner_good hd _ _ g hg)

end Family
end GI.Graph.FirstPlans.Alternative.Promoted
