module

public import GIReduce.Bound.Ordinary.Elementary.Survey

@[expose] public section

/-!
# Descent through arbitrary interleavings of elementary and prior steps

The traversal spends ordinary and classified requests in their
original order. Correctness looks only at the questions actually
issued. The size bounds apply even when all replies are arbitrary.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {B : Slice (j.single hd).J}
    {ord : ExceptionalOrder.{0} d a} {r : Rates} (he : F.Exact)
    (s : Matching.Kit c q r j a b) (e : ℕ)

def ret {k : ℕ} (p : Layers.Run F hd B) (z : (j.single hd).Pairs) :
    Ticket.Tree F hd q k (j.single hd).Pairs :=
  let t := Layers.back p e z
  .charge t.2 (.done t.1)

def walk : {B : Slice (j.single hd).J} → Chain F hd c ord B →
    (j.single hd).Pairs → Ticket.Tree F hd q c.index (j.single hd).Pairs
  | _, .done p _, z => ret e p z
  | _, .stop p _, z => ret e p z
  | _, .step p _ m next, z =>
    (walk next z).bind fun y => (m.run he s e y).bind (ret e p)

variable (P : Chain F hd c ord B) (z : (j.single hd).Pairs)
    (f : Ticket.Answers F hd q c.index)

theorem walk_short (hz : (j.single hd).ShortList z) :
    (j.single hd).ShortList ((walk he s e P z).run f) := by
  cases P with
  | done p _ | stop p _ => exact Layers.back_short p e z hz
  | step p y m next =>
    simp only [walk,Query.run_bind]
    exact Layers.back_short p e _ (m.short he s e _ f)

theorem walk_valid (hs : (j.single hd).ShortList z) (hz : (j.single hd).Valid P.last z)
    (hf : ∀ u ∈ (walk he s e P z).requests f, u.Good (f u)) :
    (j.single hd).Valid B ((walk he s e P z).run f) := by
  induction P with
  | done p _ | stop p _ => exact Layers.back_valid p e z hz
  | step p y m next ih =>
    simp only [walk,Query.run_bind]
    simp only [walk,Query.requests_bind,ret,Query.requests,List.append_nil] at hf
    apply Layers.back_valid
    exact m.valid he s e _ f (ih hz (fun u hu => hf u (List.mem_append_left _ hu)))
      (walk_short he s e next z f hs) (fun u hu => hf u (List.mem_append_right _ hu))

theorem walk_calls (hz : (j.single hd).ShortList z) :
    ((walk he s e P z).requests f).length ≤
      P.rounds * (branchCalls a r).eval (Scales.mk d).P j.measure := by
  induction P with
  | done | stop => exact Nat.zero_le _
  | step p y m next ih =>
    simp only [walk,Query.requests_bind,ret,Query.requests,List.append_nil,List.length_append,
      Layers.Path.rounds,Nat.succ_mul]
    exact Nat.add_le_add ih (m.priced s e he _ f (walk_short he s e next z f hz)).2

def roundPrice (a b e : ℕ) (r : Rates) := (branchPrice a b e r).plus (Layers.backPrice e)

theorem walk_price (hz : (j.single hd).ShortList z) :
    (walk he s e P z).localCost f ≤
      P.rounds * (roundPrice a b e r).eval (Scales.mk d).F j.measure := by
  have hu := Monomial.plus_eval (branchPrice a b e r) (Layers.backPrice e) (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure)
  induction P with
  | done p _ | stop p _ =>
    simp only [walk,ret,Query.localCost,Nat.add_zero,Layers.Path.rounds,one_mul]
    exact (Layers.back_price p e z).trans ((Nat.le_add_left _ _).trans hu)
  | step p y m next ih =>
    simp only [walk,Query.localCost_bind,ret,Query.localCost,Nat.add_zero,Layers.Path.rounds,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.add_le_add
      (m.priced s e he _ f (walk_short he s e next z f hz)).1 (Layers.back_price p e _)).trans hu)

theorem walk_fit :
    Nat.card B.group * (((walk he s e P z).requests f).map Ticket.order).prod ≤
      Nat.card P.last.group := by
  induction P with
  | done p _ | stop p _ =>
    simp only [walk,ret,Query.requests,List.map_nil,List.prod_nil,Nat.mul_one]
    exact Subgroup.card_le_of_le p.ascending
  | step p y m next ih =>
    simp only [walk,Query.requests_bind,ret,Query.requests,List.append_nil]
    rw [List.map_append,List.prod_append,Nat.mul_comm _ (List.prod _),← Nat.mul_assoc]
    apply le_trans _ ih
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Subgroup.card_le_of_le p.ascending)
      (m.product he s e _ f)).trans_eq (Slice.card_mul _ _ y.strict.le))

end GI.Faithful.Ordinary.Elementary.Completion
