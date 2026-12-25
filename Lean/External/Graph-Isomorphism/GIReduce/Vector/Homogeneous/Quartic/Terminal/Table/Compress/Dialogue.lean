module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Compress.Pair

@[expose] public section

/-!
# Adaptive replacement of projected questions

Every call is replaced at its original position in the trace. The
induced service supplies its reply verbatim. Preserving the two operand
sets suffices for projected soundness even when no kernel containment
is known. The single-block hypothesis is used for the request shape.
-/

namespace GI.Vector.Homogeneous.Terminal.Compress

open GI.Faithful GI.Tables

variable {G L α : Type} [Group G] [Group L] {k s d n W : ℕ} {μ : G →* L} {r : Rates}

variable (R : Numbered k s G) (t : Tables.Input G)
    (q : Dialogue d r n G k α) (f : ∀ w : Call d r n G k, w.val.Reply)

def move (w : Call d r n G k) : Call d r n G k where
  val := question R w.val
  small := ⟨w.small.blocks,w.small.extra⟩
  degree := w.degree

def charge (w : Call d r n G k) :=
  (w.val.measure R + t.measure R ^ bits) * (w.val.measure R + t.measure R) ^ r.operation

def issue (w : Call d r n G k) : Dialogue d r n G k w.val.Reply :=
  .charge (charge R t w) (.ask (move R w) .done)

def apply : Dialogue d r n G k α := q.substitute (issue R t)

theorem requests :
    (apply R t q).requests f = (q.requests (Query.induced (issue R t) f)).map (move R) := by
  rw [apply,Query.requests_substitute,List.map_eq_flatMap]
  rfl

theorem localCost :
    (apply R t q).localCost f = q.totalCost (Query.induced (issue R t) f) (charge R t) := by
  rw [apply,Query.localCost_substitute,Query.totalCost]
  rfl

theorem single (h : Singles q) : Singles (apply R t q) := by
  intro g w hw
  rw [requests] at hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hk,a,b,e⟩ := h _ v hv
  refine ⟨hk,short R a,short R b,?_⟩
  change question R v.val = _
  rw [e,pair_question]

theorem preserve {good : α → Prop}
    (hv : Sound (fun w => Projected s μ w.val) q good) :
    Sound (fun w => Projected s μ w.val) (apply R t q) good := by
  intro g hg
  rw [apply,Query.run_substitute]
  rw [requests] at hg
  apply hv
  intro w hw
  have he := hg _ (List.mem_map_of_mem (f := move R) hw)
  exact (projected_iff (μ := μ) R w.val (g (move R w))).mp he

theorem valid {good : α → Prop} (_ : Singles q)
    (hv : Sound (fun w => Projected s μ w.val) q good) :
    Sound (fun w => Projected s μ w.val) (apply R t q) good :=
  preserve R t q hv

end GI.Vector.Homogeneous.Terminal.Compress
