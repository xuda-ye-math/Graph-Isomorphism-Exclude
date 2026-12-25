module

public import Isomorphism.First.Quartic.Large.Exact
public import Isomorphism.First.Alternative.Short.Source.Compile

@[expose] public section

/-!
# Terminal queries on the quartic first channel

A short question becomes one internal presentation. The extracted reply
has precisely the same bit string on both channels. Every conversion fee
covers the degree of the internal presentation even at exponent zero.
-/

namespace GI.Quartic.Large

open GI.Faithful
open GI.Graph.FirstPlans.Alternative.Promoted (degree_charge)

variable {c : Ordinary.Rules} {d : ℕ} {x : Faithful.Input d}
    (A : Solvers c) (hd : 5 ≤ d) (e : ℕ) (layers : Bound.Monomial)
    (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)

abbrev CutAnswers (c : Ordinary.Rules) (t : Terminal x cutMonomial) :=
  ∀ z : t.frame.Request c, z.val.Reply

def cutTask := (A d hd).expand _ t.frame (Ordinary.cut_exact t)

variable (f : Responses (Exact.parameters c e layers) x)

def cutAnswers : CutAnswers c t :=
  Query.induced (Exact.convert hd e layers t hs) f

theorem cut_good (hf : ∀ j : First (Exact.parameters c e layers) x, j.val.Good (f j))
    (z : t.frame.Request c) : z.val.Good (cutAnswers hd e layers t hs f z) :=
  z.val.extract_good _ (hf (Exact.asFirst hd e layers t hs z))

theorem cut_wire (z : t.frame.Request c) :
    z.val.wireReply (cutAnswers hd e layers t hs f z) =
      (Exact.asFirst hd e layers t hs z).val.encodeReply (f (Exact.asFirst hd e layers t hs z)) :=
  z.val.extract_wire _

theorem cut_charge :
    (cutTask A hd t).localCost (cutAnswers hd e layers t hs f) +
      ((cutTask A hd t).requests (cutAnswers hd e layers t hs f)).length ≤
      (Exact.firstBody hd (A d hd) e layers t hs).localCost f := by
  rw [Exact.firstBody,Query.localCost_substitute]
  apply Nat.add_le_add_left
  let fee := fun z : t.frame.Request c => (Exact.convert hd e layers t hs z).localCost f
  have bound (l : List (t.frame.Request c)) : l.length ≤ (l.map fee).sum := by
    induction l with
    | nil => exact le_rfl
    | cons z l ih =>
      have h : 1 ≤ fee z :=
        (by omega : 1 ≤ z.val.internal.degree + 2).trans (degree_charge z.val e)
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.add_comm]
      exact Nat.add_le_add h ih
  exact bound _

theorem cut_price (hf : ∀ j : First (Exact.parameters c e layers) x, j.val.Good (f j))
    (z : t.frame.Request c)
    (hz : z ∈ (cutTask A hd t).requests (cutAnswers hd e layers t hs f)) :
    (z.val.wireReply (cutAnswers hd e layers t hs f z)).length ≤
      ((Exact.firstBody hd (A d hd) e layers t hs).localCost f) ^ 5 := by
  let j := Exact.asFirst hd e layers t hs z
  rw [cut_wire hd e layers t hs f z]
  apply (j.val.reply_size _ (hf j)).trans
  apply Nat.pow_le_pow_left
  apply le_trans _ (substitution_fee (cutTask A hd t) (Exact.convert hd e layers t hs) f z hz)
  exact degree_charge _ _

end GI.Quartic.Large
