module

public import GIReduce.Bound.Ordinary.Elementary.Path

@[expose] public section

/-!
# Mixed requests while returning through the completed path

Ordinary requests keep the existing admissibility predicate. A wide
elementary step alone may issue a classified residual request. Such
requests retain their original cover, layer and frame.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Bound GI.Faithful.Layer GI.Simple GI.Tables

variable {d a b k : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {c q : Rules} {ord : ExceptionalOrder.{0} d a} {r : Rates}
    {B U : Slice (j.single hd).J}

inductive Ticket (F : Frame j) (hd : 5 ≤ d) (q : Rules) (k : ℕ) where
  | ordinary (u : F.Request q)
  | vector (x : Call F hd k)

namespace Ticket

abbrev Reply : Ticket F hd q k → Type
  | .ordinary u => u.val.Reply
  | .vector x => x.Reply

abbrev Good : (w : Ticket F hd q k) → w.Reply → Prop
  | .ordinary u => u.val.Good
  | .vector x => x.Good

def order : Ticket F hd q k → ℕ
  | .ordinary _ => 1
  | .vector x => x.order

abbrev Answers (F : Frame j) (hd : 5 ≤ d) (q : Rules) (k : ℕ) :=
  ∀ w : Ticket F hd q k, w.Reply

abbrev Tree (F : Frame j) (hd : 5 ≤ d) (q : Rules) (k : ℕ) :=
  Query (fun w : Ticket F hd q k => w.Reply)

def old (f : Answers F hd q k) (u : F.Request q) : u.val.Reply := f (.ordinary u)

def extra (f : Answers F hd q k) : Call.Answers F hd k := fun x => f (.vector x)

end Ticket

namespace Step

variable (m : Step F hd c ord B U) (he : F.Exact) (s : Matching.Kit c q r j a b)
    (e : ℕ) (z : (j.single hd).Pairs) (f : Ticket.Answers F hd q c.index)

def run : Ticket.Tree F hd q c.index (j.single hd).Pairs :=
  match m with
  | .known w => Query.reindex (Reply := Ticket.Reply) Ticket.ordinary (w.run s e z)
  | .large hb hu v =>
    letI := v
    Query.reindex (Reply := Ticket.Reply) Ticket.vector
      (Call.send he hb hu s.prior.affine s.prior.price z)

theorem short : (j.single hd).ShortList ((m.run he s e z).run f) := by
  cases m with
  | known w =>
    rw [run,Query.reindex_run]
    exact w.short s e z (Ticket.old f)
  | large hb hu v =>
    rw [run,Query.reindex_run]
    exact Call.short he hb hu s.prior.affine s.prior.price z (Ticket.extra f)

theorem valid (hz : (j.single hd).Valid U z) (hs : (j.single hd).ShortList z)
    (hf : ∀ w ∈ (m.run he s e z).requests f, w.Good (f w)) :
    (j.single hd).Valid B ((m.run he s e z).run f) := by
  cases m with
  | known w =>
    rw [run,Query.reindex_run]
    rw [run,Query.reindex_requests] at hf
    exact w.valid s e z (Ticket.old f) hz hs fun u hu =>
      hf (.ordinary u) (List.mem_map.mpr ⟨u,hu,rfl⟩)
  | large hb hu v =>
    rw [run,Query.reindex_run]
    rw [run,Query.reindex_requests] at hf
    exact Call.valid he hb hu s.prior.affine s.prior.price z (Ticket.extra f) hz
      fun x hx => hf (.vector x) (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem product :
    (((m.run he s e z).requests f).map Ticket.order).prod ≤ Nat.card (B.factor U) := by
  cases m with
  | known w =>
    rw [run,Query.reindex_requests,List.map_map]
    simpa [Function.comp_def,Ticket.order] using
      (Nat.succ_le_of_lt (Nat.card_pos (α := B.factor U)))
  | large hb hu v =>
    rw [run,Query.reindex_requests,List.map_map]
    exact Call.product he hb hu s.prior.affine s.prior.price z (Ticket.extra f)

end Step
end GI.Faithful.Ordinary.Elementary.Completion
