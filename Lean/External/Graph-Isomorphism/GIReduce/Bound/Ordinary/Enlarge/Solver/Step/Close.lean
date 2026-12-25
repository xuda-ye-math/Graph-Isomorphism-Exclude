module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Compile

@[expose] public section

/-!
# Local mixed action of the complete ordinary routing step

The active ledgers give a fourth-power bound for the flattened
child list. Its price is the cost of the routing plus one local
expansion for each of the reached open questions.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Tasks GI.Faithful.Inflated

variable {d a k b : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {C c q : Rules} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    {v w : Monomial}
universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request C => z.val.Reply) x) {work calls : ℕ}

variable {go} (H : ∀ p : F.Open ht hd k, Piece go work calls p)
    (P : ActiveStep v w (fun p => (H p).body)) (f : R.ShortAnswers C)


namespace ActiveStep

variable (hl : B.label x = F.taskLabel) (hm : B.mass x = F.taskMass)

include hl hm

theorem mixed_balanced : B.Allowance x (mixedVisits H P f) := by
  apply Branch.grouped _ Open.allowance Open.equations B x (fun p => (H p).visits f)
  · rw [hl]
    intro he
    cases he
  · exact fun p hp => (H p).fourth f (P.inside f p hp)
  · rw [hm]
    apply (Nat.cast_le.mpr (P.charge f)).trans
    rewrite [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((by decide : 2^18 ≤ 2^48).trans GI.CFSG.Scale.ledger_ge))
      (Nat.cast_nonneg _)
  rw [hm]
  apply (Nat.cast_le.mpr (P.equations f)).trans
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

def action (he : u.Reply = B.Reply x)
    (hg : ∀ y, u.Good y → B.Good x (cast he y)) :
    Branch.Action go (v.eval (Scales.mk d).F u.measure + (7+6*F.taskMass)*2 * work)
      (w.eval (Scales.mk d).P u.measure + (7+6*F.taskMass)*2 * calls) where
  body := P.body.bind (fun y => .done (cast he y))
  visits := mixedVisits H P
  valid f hf hr := by
    unfold ValidShort at hf
    simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
    rw [Query.run_bind,Query.run]
    exact hg _ (mixed_valid H P f hf hr)
  localCost f := by
    rw [Query.localCost_bind,Query.localCost,add_zero]
    exact mixed_work H P f
  requests f := by
    rw [Query.requests_bind,Query.requests,List.append_nil]
    exact mixed_calls H P f
  balanced f := mixed_balanced H P f hl hm

end ActiveStep

end GI.Faithful.Ordinary.Frame
