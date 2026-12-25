module

public import GIReduce.Bound.Ordinary.Exact.Linear
public import GIReduce.Bound.SingleExponential.Exact.Priced

@[expose] public section

/-!
# Ordinary frames with a single prepaid traversal

The first test follows the prescribed kernel chain, using its short
width threshold. A completed chain asks its one top question. Every
other chain starts the mixed execution at a positive task mass.

The replay machine is charged once for the entire invocation. It must
run on the original payload, degree and transcript with that reserve.
The local counters of the older reduction are neither added to the
reserve nor exposed as input. The ordered calls, even under arbitrary
replies, are preserved by this change of accounting.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.Faithful GI.Faithful.Ordinary

universe u v w

section Dialogue

variable {Q : Type u} {R : Q → Type v} {α : Type w}

/-- Retain the adaptive dialogue, whose RAM replay is funded at the root. -/
def dialogue : Query R α → Query R α
  | .done a => .done a
  | .ask z k => .ask z fun r => dialogue (k r)
  | .charge _ q => dialogue q

variable (f : ∀ z, R z) (p : Query R α)

theorem run : (dialogue p).run f = p.run f := by
  induction p with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask z _ ih => exact ih (f z)

theorem requests : (dialogue p).requests f = p.requests f := by
  induction p with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask z _ ih => exact congrArg (List.cons z) (ih (f z))

theorem localCost : (dialogue p).localCost f = 0 := by
  induction p with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask z _ ih => exact ih (f z)

end Dialogue

variable {d : ℕ} {j : Internal d} {hd : 5 ≤ d} {p : Rules}

/-- Calls and all three group parameters are unchanged. The single
quotient exit also needs room for the one-coordinate top packet. -/
def rules (p : Rules) : Rules :=
  {p with prices := ⟨⟨1,1⟩,p.prices.calls,packetPrice.plus p.prices.bits⟩}

def reserve (j : Internal d) := workScale d * j.measure

theorem work_le (j : Internal d) : workScale d ≤ reserve j :=
  Nat.le_mul_of_pos_right _ ((by decide : 0 < 16).trans_le j.min_measure)

theorem measure_le (j : Internal d) : j.measure ≤ reserve j :=
  Nat.le_mul_of_pos_left _ (work_pos d)

abbrev Task (F : Frame j) (p : Rules) :=
  Query (fun z : F.Request p => z.val.Reply) j.Reply

abbrev Continuation (p : Rules) (d : ℕ) (hd : 5 ≤ d) :=
  ∀ (j : Internal d) (F : Frame j), F.Exact → ¬ F.Reached hd → Task F p

def widen (F : Frame j) (z : F.Request p) : F.Request (rules p) :=
  ⟨z.val,z.property.bits.trans ((Nat.le_add_left _ _).trans (p.bits 0 j)),
    z.property.top,z.property.degree,z.property.index⟩

def question (p : Rules) (F : Frame j) (h : F.Reached hd) : F.Request (rules p) :=
  ⟨(F.question hd).pureTop,F.reached_allowed hd (rules p) h
    ((Nat.le_add_right _ _).trans (p.bits 0 j))⟩

variable (A : Continuation p d hd)

def body (F : Frame j) (he : F.Exact) : Task F (rules p) :=
  if h : F.Reached hd then
    .ask (question p F h) fun z => .done (F.process hd 0 z).1
  else Query.reindex (widen F) (A j F he h)

def solver : Ordinary.Exact.Solver (rules p) d where
  expand j F he := .charge (reserve j) (dialogue (body A F he))

theorem charge (F : Frame j) (he : F.Exact)
    (f : ∀ z : F.Request (rules p), z.val.Reply) :
    ((solver A).expand j F he).localCost f = reserve j := by
  rw [solver,Query.localCost,localCost,Nat.add_zero]

theorem correct
    (ha : ∀ j (F : Frame j) he h (f : ∀ z : F.Request p, z.val.Reply),
      (∀ z ∈ (A j F he h).requests f, z.val.Good (f z)) → j.Good ((A j F he h).run f)) :
    (solver A).Correct := by
  intro j F he f
  simp only [solver,Query.run,Query.requests,run,requests,body]
  split
  · rename_i h
    intro hf
    exact F.process_good hd 0 _ (hf (question p F h) (List.mem_cons_self ..))
  · rename_i h
    intro hf
    have heq := Query.reindex_run (widen F) f (A j F he h)
    have hr := Query.reindex_requests (widen F) f (A j F he h)
    exact heq.symm ▸ ha j F he h (fun z => f (widen F z)) (fun z hz =>
      hf (widen F z) (hr.symm ▸ List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem priced
    (hc : ∀ j (F : Frame j) he h (f : ∀ z : F.Request p, z.val.Reply),
      ((A j F he h).requests f).length ≤ p.prices.calls.eval (requestScale d) j.measure) :
    GI.SingleExponential.Exact.Priced (solver A) := by
  intro j F he f
  refine ⟨?_,?_,fun z _ => z.property.bits⟩
  · rw [charge]
    change workScale d * j.measure ≤ workScale d ^ 1 * j.measure ^ 1
    rw [pow_one,pow_one]
  · change (Query.requests f (dialogue (body A F he))).length ≤
      p.prices.calls.eval (requestScale d) j.measure
    rw [requests,body]
    split
    · exact p.prices.calls.pos (request_pos d) ((by decide : 1 ≤ 16).trans j.min_measure)
    · rename_i h
      have hr := Query.reindex_requests (widen F) f (A j F he h)
      exact (congrArg List.length hr).trans_le
        ((List.length_map _).trans_le (hc j F he h (fun z => f (widen F z))))

end GI.SingleExponential.Frames
