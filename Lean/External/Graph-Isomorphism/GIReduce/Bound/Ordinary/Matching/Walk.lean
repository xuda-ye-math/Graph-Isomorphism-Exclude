module

public import GIReduce.Bound.Ordinary.Matching.Mode
public import GIReduce.Bound.Ordinary.Layers.Walk

@[expose] public section

/-!
# Return through the extended chain

Only replies on the actually traversed path are used to prove
correctness. The questions during descent may depend on those
replies. Length and call counts have no correctness premise.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {B : Slice (j.single hd).J}
    {ord : ExceptionalOrder.{0} d a} {r : Rates} (s : Kit c q r j a b) (e : ℕ)

def walk : {B : Slice (j.single hd).J} → Chain F hd c ord B →
    (j.single hd).Pairs → Layers.Dialogue F q (j.single hd).Pairs
  | _, .done p _, z => Layers.ret e p z
  | _, .stop p _, z => Layers.ret e p z
  | _, .step p _ m next, z =>
    (walk next z).bind fun y => (m.run s e y).bind (Layers.ret e p)

variable (P : Chain F hd c ord B) (z : (j.single hd).Pairs)
    (f : ∀ u : F.Request q, u.val.Reply)

theorem walk_short (hz : (j.single hd).ShortList z) :
    (j.single hd).ShortList ((walk s e P z).run f) := by
  cases P with
  | done p _ | stop p _ => exact Layers.back_short p e z hz
  | step p y m next =>
    simp only [walk,Query.run_bind]
    exact Layers.back_short p e _ (m.short s e _ f)

theorem walk_valid (hs : (j.single hd).ShortList z) (hz : (j.single hd).Valid P.last z)
    (hf : ∀ u ∈ (walk s e P z).requests f, u.val.Good (f u)) :
    (j.single hd).Valid B ((walk s e P z).run f) := by
  induction P with
  | done p _ | stop p _ => exact Layers.back_valid p e z hz
  | step p y m next ih =>
    simp only [walk,Query.run_bind]
    simp only [walk,Query.requests_bind,Layers.ret,Query.requests,List.append_nil] at hf
    apply Layers.back_valid
    apply m.valid s e _ f (ih hz (fun u hu => hf u (List.mem_append_left _ hu)))
    · exact walk_short s e next z f hs
    exact fun u hu => hf u (List.mem_append_right _ hu)

theorem walk_calls (hz : (j.single hd).ShortList z) :
    ((walk s e P z).requests f).length ≤ P.rounds * (branchCalls a r).eval (Scales.mk d).P j.measure := by
  induction P with
  | done | stop => exact Nat.zero_le _
  | step p y m next ih =>
    simp only [walk,Query.requests_bind,Layers.ret,Query.requests,List.append_nil,List.length_append,
      Layers.Path.rounds,Nat.succ_mul]
    exact Nat.add_le_add ih (m.priced s e _ f (walk_short s e next z f hz)).2

def roundPrice (a b e : ℕ) (r : Rates) := (branchPrice a b e r).plus (Layers.backPrice e)

theorem walk_price (hz : (j.single hd).ShortList z) :
    (walk s e P z).localCost f ≤ P.rounds * (roundPrice a b e r).eval (Scales.mk d).F j.measure := by
  have hu := Monomial.plus_eval (branchPrice a b e r) (Layers.backPrice e) (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure)
  induction P with
  | done p _ | stop p _ =>
    simp only [walk,Layers.ret,Query.localCost,Nat.add_zero,Layers.Path.rounds,one_mul]
    exact (Layers.back_price p e z).trans ((Nat.le_add_left _ _).trans hu)
  | step p y m next ih =>
    simp only [walk,Query.localCost_bind,Layers.ret,Query.localCost,Nat.add_zero,Layers.Path.rounds,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.add_le_add (m.priced s e _ f (walk_short s e next z f hz)).1
      (Layers.back_price p e _)).trans hu)

end GI.Faithful.Ordinary.Matching
