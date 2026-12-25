module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Billing
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Uniform
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Compile
public import Isomorphism.First.Quartic.Ordinary.Residual.Credit

@[expose] public section

/-!
# The cost of a visible auxiliary trace

The two ordered projections of the trace charge every event, even
when a recursive invocation emits no external requests. Each actual
child has a correct output by the installed program invariant. A
bound on the auxiliary input and on correct auxiliary replies thus
suffices to pay for the whole recorded tape at a reached job.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Invocation

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Quartic.Large.Linear GI.Tasks
open Jobs Regular Regular.ElementaryControl Regular.Comparison

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
  (a : Invocation U) (z : a.X.Job)

abbrev auxStep := a.I.run z (a.P.recall (.inr z))

theorem aux_visits_bound (x : (Jobs.family a.R t e hd k).Node) :
    (a.P.trace x a.f).length ≤ a.P.count a.f x := by
  rw [a.P.unfold_count x a.f]
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  have h := List.length_le_sum_of_one_le
    ((a.P.trace x a.f).map (fun q => a.P.count a.f ((Jobs.family a.R t e hd k).next x q)))
    (by
      intro i hi
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hi
      exact a.P.count_pos _ _)
  rwa [List.length_map] at h

abbrev auxLabel := Wire.Label (Jobs.family a.R t e hd k) (a.R.Request t.rules) (.inr z)

theorem aux_visits_queries (l : List (a.auxLabel z)) :
    l.length ≤ (l.filterMap Sum.getLeft?).length +
      (l.flatMap (Wire.requests a.P a.f (.inr z))).length := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    cases v <;> simp only [List.length_cons,List.filterMap_cons,List.flatMap_cons,
      Sum.getLeft?,Wire.requests,List.length_append,List.length_nil,List.cons_append] <;> omega

theorem aux_trace_length {s : Raised.Plan} (hs : Covers d t s)
    (hz : a.reached z) (hN : a.credit ≤ N) {l : Regular.Layers.Script}
    (trace : Jobs.Visible.Trace a.P a.f z (a.auxStep z) l) :
    l.length ≤ capacity s N := by
  obtain ⟨xs,rfl,hv,hr⟩ := trace
  rw [List.length_map]
  have h := a.aux_visits_queries z xs
  rw [hv,hr] at h
  have hb := a.billedCount (.inr z) hN hz hs
  erw [a.P.unfold_execute (.inr z)] at hb
  exact h.trans ((Nat.add_le_add (a.aux_visits_bound (.inr z)) le_rfl).trans hb)

abbrev auxiliaryWire := Jobs.Visible.visibleWire a.R t e hd k

theorem aux_external (hN : a.credit ≤ N) (q : a.R.Request t.rules) :
    (q.val.wireReply (a.f q)).length ≤ Initial.response t N := by
  have hr := q.property.bits.trans (Initial.power_le t.rules.prices.bits a.j
      (a.param_bound hN) (a.measure_bound hN))
  exact Large.Whole.reply_size q.val (a.f q) (a.hf q) hr

theorem aux_regular (hN : a.credit ≤ N) (y : Mixed.Ticket a.R e) :
    ((a.auxiliaryWire).output (.inl y) ((a.P.execute (.inl y)).run a.f)).length ≤
      (Initial.power t.domain N + 2)^5 :=
  (y.job.reply_size _ (a.correct (.inl y))).trans
    (Nat.pow_le_pow_left (Nat.add_le_add (y.job.degree_le_measure.trans (a.ticket_bound y hN)) le_rfl ) _)

theorem aux_internal {C : ℕ} (hN : a.credit ≤ N)
    (hc : ∀ v : a.X.Job, ((packetAt v).output ((a.P.execute (.inr v)).run a.f)).length ≤ C)
    (x : (Jobs.family a.R t e hd k).Node) :
    (a.auxiliaryWire.output x ((a.P.execute x).run a.f)).length ≤ C + (Initial.power t.domain N + 2)^5 := by
  rcases x with y|v
  · exact (a.aux_regular hN y).trans (Nat.le_add_left _ _)
  · exact (hc v).trans (Nat.le_add_right _ _)

theorem aux_reply {C : ℕ} (hN : a.credit ≤ N)
    (hc : ∀ v : a.X.Job, ((packetAt v).output ((a.P.execute (.inr v)).run a.f)).length ≤ C)
    (b : a.auxLabel z) : (a.auxiliaryWire.reply a.P a.f (.inr z) b).length ≤
      C + (Initial.power t.domain N + 2)^5 + Initial.response t N := by
  rcases b with c|q
  · exact (a.aux_internal hN hc ((Jobs.family a.R t e hd k).next (.inr z) c)).trans
      (Nat.le_add_right _ _)
  · exact (a.aux_external hN q).trans (Nat.le_add_left _ _)

def auxSourcePrice (t s : Raised.Plan) (N V C : ℕ) :=
  2+N+N+N+V+capacity s N+
    capacity s N * (2*(C+(Initial.power t.domain N+2)^5+Initial.response t N)+1)

/-- Every display of this installation satisfies the same source bound. -/
theorem aux_within {V C : ℕ} {s : Raised.Plan} (hs : Covers d t s)
    (hz : a.reached z) (hN : a.credit ≤ N)
    (hv : (packetAt z).word.length ≤ V)
    (hc : ∀ v : a.X.Job, ((packetAt v).output ((a.P.execute (.inr v)).run a.f)).length ≤ C) :
    Jobs.Visible.Within a.P a.f z (a.auxStep z) (auxSourcePrice t s N V C) := by
  intro l trace
  have hl := a.aux_trace_length z hs hz hN trace
  obtain ⟨xs,rfl,_,_⟩ := trace
  rw [List.length_map] at hl
  have ht := Initial.tape_length xs (a.auxiliaryWire.ask (.inr z)) (a.auxiliaryWire.reply a.P a.f (.inr z))
    _ (fun b _ => a.aux_reply z hN hc b)
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add le_rfl (a.degree_bound hN))
       (a.scale_bound hN)) (a.work_bound hN)) hv) ?_) (ht.trans (Nat.mul_le_mul hl le_rfl))
  change (xs.map (fun b => (a.auxiliaryWire.ask (.inr z) b, a.auxiliaryWire.reply a.P a.f (.inr z) b))).length ≤ _
  rwa [List.length_map]

end GI.Quartic.OrdinaryRAM.Invocation
