module

public import Isomorphism.First.Alternative.Promoted.Plan
public import Isomorphism.First.Alternative.Promoted.Entry

@[expose] public section

/-!
# A source algorithm for the unrestricted strategy

There is one local partition program followed by a fixed promotion
program and a synchronous ordinary block. No work is delegated to a
local shortcut scanner or to a separate pullback routine.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.RAM GI.Faithful Candidate Candidate.Source

structure Continuation (k : ℕ) (B : Family) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree),
    (Scales.mk d).P < x.degree+2 → ∀ g : Replies B.strategy.params x,
    (∀ y : Proposal B.strategy.params x, y.val.Good (g y)) →
    let t := B.pick.choose hd x hs
    let q := B.inner hd t hs.le
    ∃ n, Eval (channel k x g) code (live x.degree (FrameTable.Promotion.output t))
      (live x.degree (t.promote.encodeReply (q.run g))) (q.requests g) n ∧
      n ≤ A*(x.degree+2+d+q.localCost g)^b

def source (k : ℕ) (cut : Program) (ordinary : Block) : Block :=
  .seq (.basic (.seq cut (FrameTable.Promotion.word (6+k)))) ordinary

variable {k : ℕ} {B : Family} (C : Partitioner k B.pick) (R : Continuation k B)

def algorithm : Algorithm k B.strategy where
  code := source k C.code R.code
  A := 1+C.coefficient+R.A
  b := max C.power R.b
  run := by
    intro d hd x hs hp g hg
    obtain ⟨n,hr,hn⟩ := R.run d hd x hs hp g hg
    have left := Eval.basic (C := channel k x g) (C.enter x hd hs hp)
      (fun a => live_clean a _ _)
    have both := Eval.seq left hr
    rw [List.nil_append] at both
    dsimp only
    rw [B.same_packet hd g hs hp hg,(B.agreement hd g hs hp).2.1,
      (B.agreement hd g hs hp).2.2]
    exact ⟨_,both,sum_bound (by omega) (by omega) (by omega) le_rfl hn⟩

theorem program_eq :
    (algorithm C R).expansion.body = lower k (source k C.code R.code) ∧
      (algorithm C R).A = 1+C.coefficient+R.A ∧
      (algorithm C R).b = max C.power R.b := ⟨rfl,rfl,rfl⟩

end GI.Graph.FirstPlans.Alternative.Promoted
