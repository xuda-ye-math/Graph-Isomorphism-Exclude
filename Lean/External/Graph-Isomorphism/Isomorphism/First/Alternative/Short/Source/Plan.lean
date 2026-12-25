module

public import Isomorphism.First.Alternative.Ordinary.Charges
public import Isomorphism.First.Alternative.Short.Compress.Reply

@[expose] public section

/-!
# Terminal requests before internalization

The cost of the converted query includes one positive fee per issued
request. Each reply in the numbered source action is the original
internal reply, so its entire representation is bounded by that fee
raised to the fifth power.
-/

namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.Faithful GI.Faithful.Ordinary

private theorem covered {α : Type} (l : List α) (f : α → ℕ) (h : ∀ i, 1 ≤ f i) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons]
    have := h a
    omega

namespace Family

variable (B : Family) {d : ℕ} (hd : 5 ≤ d) {x : Faithful.Input d}
    (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)

def cutTask := (B.solver d hd).expand _ t.frame (cut_exact t)

abbrev CutAnswers := ∀ z : t.frame.Request B.rules, z.val.Reply

def convert (hs : 1 ≤ x.degree) (z : t.frame.Request B.rules) :
    Query (fun j : B.strategy.params.First x => j.val.Reply) z.val.Reply :=
  Ordinary.Solver.convert B.operation t hs z

theorem first_form : B.firstBody hd t hs = (B.cutTask hd t).substitute (B.convert t hs) := rfl

def cutAnswers (hs : 1 ≤ x.degree) (f : B.Responses x) : B.CutAnswers t :=
  Query.induced (B.convert t hs) f

variable (f : B.Responses x)

theorem cut_good (hf : ∀ j : B.strategy.params.First x, j.val.Good (f j))
    (z : t.frame.Request B.rules) : z.val.Good (B.cutAnswers t hs f z) :=
  z.val.extract_good _ (hf (asFirst t B.operation hs z))

theorem cut_charge :
    (B.cutTask hd t).localCost (B.cutAnswers t hs f) +
      ((B.cutTask hd t).requests (B.cutAnswers t hs f)).length ≤
      (B.firstBody hd t hs).localCost f := by
  rw [B.first_form,Query.localCost_substitute]
  refine Nat.add_le_add_left (covered _ _ ?_) _
  intro z
  change 1 ≤ z.val.conversionFee B.operation + 0
  exact (by omega : 1 ≤ z.val.internal.degree+2).trans (degree_charge z.val B.operation)

theorem cut_wire (z : t.frame.Request B.rules) :
    z.val.wireReply (B.cutAnswers t hs f z) =
      (asFirst t B.operation hs z).val.encodeReply (f (asFirst t B.operation hs z)) :=
  z.val.extract_wire _

theorem cut_price (hf : ∀ j : B.strategy.params.First x, j.val.Good (f j))
    (z : t.frame.Request B.rules)
    (hz : z ∈ (B.cutTask hd t).requests (B.cutAnswers t hs f)) :
    (z.val.wireReply (B.cutAnswers t hs f z)).length ≤
      ((B.firstBody hd t hs).localCost f)^5 := by
  let j : B.strategy.params.First x := asFirst t B.operation hs z
  have hj : j ∈ (B.firstBody hd t hs).requests f := by
    rw [B.first_form,Query.requests_substitute]
    exact List.mem_flatMap.mpr ⟨z,hz,List.mem_cons_self⟩
  rw [B.cut_wire t hs f z]
  exact (j.val.reply_size _ (hf j)).trans
    (Nat.pow_le_pow_left (B.first_size hd t hs f j hj).2 _)

end Family
end GI.Graph.FirstPlans.Alternative.Promoted
