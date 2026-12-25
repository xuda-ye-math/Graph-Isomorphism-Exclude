module

public import GIReduce.Bound.Ordinary.Layers.Mode

@[expose] public section

/-!
# Return through the mixed chain

Only replies on the actually traversed path are used to prove
correctness. The questions during descent may depend on those
replies. Length and call counts have no correctness premise.
-/

namespace GI.Faithful.Ordinary.Layers

open GI.Bound GI.Faithful.Layer

variable {d a b : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {B : Slice (j.single hd).J}
    (s : Access c q j a b) (e : ℕ)

def ret (p : Run F hd B) (z : (j.single hd).Pairs) : Dialogue F q (j.single hd).Pairs :=
  let r := back p e z
  .charge r.2 (.done r.1)

def walk : {B : Slice (j.single hd).J} → Chain F hd c B →
    (j.single hd).Pairs → Dialogue F q (j.single hd).Pairs
  | _, .done p _, z => ret e p z
  | _, .stop p _, z => ret e p z
  | _, .step p _ m next, z =>
    (walk next z).bind fun y => (m.run s e y).bind (ret e p)

variable (P : Chain F hd c B) (z : (j.single hd).Pairs)
    (f : ∀ u : F.Request q, u.val.Reply)

theorem walk_valid (hz : (j.single hd).Valid P.last z)
    (hf : ∀ u ∈ (walk s e P z).requests f, u.val.Good (f u)) :
    (j.single hd).Valid B ((walk s e P z).run f) := by
  induction P with
  | done p _ | stop p _ => exact back_valid p e z hz
  | step p y m next ih =>
    simp only [walk,Query.run_bind]
    simp only [walk,Query.requests_bind,ret,Query.requests,List.append_nil] at hf
    apply back_valid
    apply m.valid s e _ f (ih hz (fun u hu => hf u (List.mem_append_left _ hu)))
    exact fun u hu => hf u (List.mem_append_right _ hu)

theorem walk_short (hz : (j.single hd).ShortList z) :
    (j.single hd).ShortList ((walk s e P z).run f) := by
  cases P with
  | done p _ | stop p _ => exact back_short p e z hz
  | step p y m next =>
    simp only [walk,Query.run_bind]
    exact back_short p e _ (m.short s e _ f)

theorem walk_calls : ((walk s e P z).requests f).length + 1 ≤ P.rounds := by
  induction P with
  | done | stop => exact le_rfl
  | step p y m next ih =>
    simp only [walk,Query.requests_bind,ret,Query.requests,List.append_nil,List.length_append,
      Path.rounds]
    exact Nat.succ_le_succ ((Nat.add_le_add_left (m.calls s e _ f) _).trans ih)

def roundPrice (a b e : ℕ) := (stepPrice a b e).plus (backPrice e)

theorem walk_price (hz : (j.single hd).ShortList z) :
    (walk s e P z).localCost f ≤ P.rounds * (roundPrice a b e).eval (Scales.mk d).F j.measure := by
  have hu := Monomial.plus_eval (stepPrice a b e) (backPrice e) (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure)
  induction P with
  | done p _ | stop p _ =>
    simp only [walk,ret,Query.localCost,Nat.add_zero,Path.rounds,one_mul]
    exact (back_price p e z).trans ((Nat.le_add_left _ _).trans hu)
  | step p y m next ih =>
    simp only [walk,Query.localCost_bind,ret,Query.localCost,Nat.add_zero,Path.rounds,Nat.succ_mul]
    exact Nat.add_le_add ih ((Nat.add_le_add (m.priced s e _ f (walk_short s e next z f hz))
      (back_price p e _)).trans hu)

end GI.Faithful.Ordinary.Layers
