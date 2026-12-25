module

public import GIReduce.Bound.Ordinary.Elementary.Active

@[expose] public section

/-!
# The two active affine requests

Each principal request carries its origin and the two nonvanishing
proofs. A nonprincipal request carries the visible perfect section.
Both are answered with a raw generator coset in the same cover.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {q : Rules}

inductive Active (F : Ordinary.Frame j) (hd : 5 ≤ d) (q : Rules) (k : ℕ) where
  | ordinary (u : F.Request q)
  | linear (x : Call F hd k) (ha : ¬ x.request.task.topOnly F)
      (v : x.request.task.leaf.frame.V)
      (hv : x.request.task.leaf.job.origin = some v)
      (source : v ≠ 0) (target : x.request.task.leaf.job.target + v ≠ 0)
  | perfect (x : Call F hd k) (ha : ¬ x.request.task.topOnly F)
      (w : x.request.task.leaf.job.Seed)
      (hn : ¬ Principal x.request.task.leaf.frame.action x.request.task.leaf.job.f)

namespace Active

abbrev Reply : Active F hd q k → Type
  | .ordinary u => u.val.Reply
  | .linear x .. | .perfect x .. => x.request.task.Reply

abbrev Good : (y : Active F hd q k) → y.Reply → Prop
  | .ordinary u => u.val.Good
  | .linear x .. | .perfect x .. => x.request.task.Good

def order : Active F hd q k → ℕ
  | .ordinary _ => 1
  | .linear x .. | .perfect x .. => x.order

abbrev Answers (F : Ordinary.Frame j) (hd : 5 ≤ d) (q : Rules) (k : ℕ) :=
  ∀ y : Active F hd q k, y.Reply

abbrev Tree (F : Ordinary.Frame j) (hd : 5 ≤ d) (q : Rules) (k : ℕ) :=
  Query (fun y : Active F hd q k => y.Reply)

end Active

namespace Ticket

variable (he : F.Exact) (ht : 2^F.topLog ≤ cap j hd)

structure Change (t : Ticket F hd q k) where
  y : Active F hd q k
  reply : y.Reply → t.Reply
  valid : ∀ a, y.Good a → t.Good (reply a)
  same : y.order = t.order

def change : (t : Ticket F hd q k) → Change t
  | .ordinary u => ⟨.ordinary u,id,fun _ h => h,rfl⟩
  | .vector x => by
    obtain ⟨z,⟨ha⟩⟩ := x.request.active he ht
    cases z with
    | linear v hv =>
      have h := x.request.task.linear_request x.request.large v hv
      exact ⟨.linear x ha v hv h.1 h.2.1,x.request.answer he ht,
        x.request.answer_good he ht,rfl⟩
    | perfect w hn =>
      exact ⟨.perfect x ha w hn,x.request.answer he ht,x.request.answer_good he ht,rfl⟩

def ask (t : Ticket F hd q k) : Active.Tree F hd q k t.Reply :=
  .ask (t.change he ht).y fun a => .done ((t.change he ht).reply a)

variable {α : Type} (p : Tree F hd q k α) (f : Active.Answers F hd q k)

theorem ask_trace :
    (p.substitute (ask he ht)).requests f =
      (p.requests (Query.induced (ask he ht) f)).map (fun t => (t.change he ht).y) := by
  rw [Query.requests_substitute]
  induction p.requests (Query.induced (ask he ht) f) with
  | nil => rfl
  | cons t l ih => rw [List.flatMap_cons,ih]; rfl

theorem ask_price :
    (p.substitute (ask he ht)).localCost f = p.localCost (Query.induced (ask he ht) f) := by
  rw [Query.localCost_substitute]
  simp [ask,Query.localCost]

theorem ask_good
    (hf : ∀ y ∈ (p.substitute (ask he ht)).requests f, y.Good (f y))
    (t : Ticket F hd q k) (h : t ∈ p.requests (Query.induced (ask he ht) f)) :
    t.Good (Query.induced (ask he ht) f t) := by
  rw [ask_trace] at hf
  exact (t.change he ht).valid _ (hf _ (List.mem_map.mpr ⟨t,h,rfl⟩))

theorem ask_product :
    (((p.substitute (ask he ht)).requests f).map Active.order).prod =
      ((p.requests (Query.induced (ask he ht) f)).map order).prod := by
  rw [ask_trace,List.map_map]
  congr 2
  exact funext fun t => (t.change he ht).same

end Ticket
end GI.Faithful.Ordinary.Elementary.Completion
