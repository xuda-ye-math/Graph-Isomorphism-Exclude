module

public import Isomorphism.Controller.Greedy
public import GIMachine.Graph.Controller.Verdict

@[expose] public section

/-!
# Interaction between the graph data and the assignment vector

All scans use two counters outside register 30, whose contents
survive a trial. A successful reply only changes the assignment.
-/

namespace GI.Graph.Greedy

open RAM RAM.GraphControl RAM.Gate

variable {n deg : ℕ} {r t : Rows n} {G H : SimpleGraph (Fin n)}
  {p : Matching G H} {a b : Fin n}

noncomputable def base (deg : ℕ) (r t : Rows n) (p : Matching G H) : State :=
  (anchored deg r t).set 30 ((Codec.nat.vector n).put p.fieldsOf)

noncomputable def row (deg : ℕ) (r t : Rows n) (a : Fin n) (p : Matching G H) : State :=
  (base deg r t p).set 9 (ones (a.val+1))

noncomputable def point (deg : ℕ) (r t : Rows n) (a b : Fin n) (p : Matching G H) : State :=
  (row deg r t a p).set 3 (ones (b.val+1))

theorem base_empty (hd : 31 ≤ deg) {i : ℕ} (hi : i < 14 ∧ i ≠ 7) :
    (base deg r t p).reg i = [] :=
  (State.set_other _ (by omega) _).trans (anchored_empty hd (.inl hi))

theorem row_empty (hd : 31 ≤ deg) {i : ℕ} (hi : i < 14 ∧ i ≠ 7 ∧ i ≠ 9) :
    (row deg r t a p).reg i = [] :=
  (State.set_other _ hi.2.2 _).trans (base_empty hd ⟨hi.1,hi.2.1⟩)

theorem point_empty (hd : 31 ≤ deg) {i : ℕ} (hi : i < 14 ∧ i ≠ 7 ∧ i ≠ 9 ∧ i ≠ 3) :
    (point deg r t a b p).reg i = [] :=
  (State.set_other _ hi.2.2.2 _).trans (row_empty hd ⟨hi.1,hi.2.1,hi.2.2.1⟩)

theorem point_spec (hd : 31 ≤ deg) :
    Holds mayCompare (point deg r t a b p) (eligible r t p.fieldsOf a b) (checkFee n) := by
  have empty (i) (hi : i < 14 ∧ i ≠ 7 ∧ i ≠ 9 ∧ i ≠ 3) :
      (point deg r t a b p).reg i = [] := point_empty hd hi
  have hc : Scratch (point deg r t a b p) :=
    ⟨empty _ (by decide),empty _ (by decide),empty _ (by decide)⟩
  exact mayCompare_spec hc rfl (empty _ (by decide)) (empty _ (by decide))
    (empty _ (by decide)) p.fieldsOf p.fields_bound rfl a b rfl rfl rfl rfl rfl rfl rfl

theorem point_commit (hd : 31 ≤ deg) (u : Rooted.Map G H a b)
    (unused : p.Unused (Rooted.At H b)) :
    RunsTo commit ((point deg r t a b p).set 0 (Rooted.wire (some u)))
      (point deg r t a b (p.insert (assigned u) unused)) (commitFee n) := by
  let s := ((anchored deg r t).set 9 (ones (a.val+1))).set 3 (ones (b.val+1))
  have empty (i : ℕ) (hi : i < 14 ∧ i ≠ 7 ∧ i ≠ 9 ∧ i ≠ 3) : s.reg i = [] :=
    (State.set_other _ hi.2.2.2 _).trans ((State.set_other _ hi.2.2.1 _).trans
      (anchored_empty hd (.inl ⟨hi.1,hi.2.1⟩)))
  have hc : Scratch s := ⟨empty _ (by decide),empty _ (by decide),empty _ (by decide)⟩
  have eq (q : Matching G H) :
      point deg r t a b q = s.set 30 ((Codec.nat.vector n).put q.fieldsOf) := by
    unfold point row base
    rw [State.swap_set _ (show 30 ≠ 9 by decide),State.swap_set _ (show 30 ≠ 3 by decide)]
  rw [eq,eq,assigned_fields u unused]
  exact commit_yes hc rfl (empty _ (by decide)) (empty _ (by decide)) (empty _ (by decide))
    (empty _ (by decide)) p.fieldsOf (Rooted.sparse u) p.fields_bound (sparse_bound u)

theorem base_verdict (hd : 31 ≤ deg) (hr : Presents r G) (done : ∀ a, Settled r p a) :
    ∃ answer, Correct G H answer ∧
      RunsTo verdict (base deg r t p) ((base deg r t p).set 1 ((Codec.answer n).put answer))
        (verdictFee n) := by
  have empty (i) (hi : i < 14 ∧ i ≠ 7) : (base deg r t p).reg i = [] := base_empty hd hi
  have hc : Scratch (base deg r t p) :=
    ⟨empty _ (by decide),empty _ (by decide),empty _ (by decide)⟩
  have run := verdict_run hc rfl (empty _ (by decide)) p.fieldsOf p.fields_bound
    rfl (empty _ (by decide)) (empty _ (by decide))
  by_cases full : ∀ i, p.fieldsOf i ≠ 0
  · obtain ⟨σ,hσ,eq⟩ := Matching.readback_wire full
    refine ⟨some σ,hσ,?_⟩
    rw [eq]
    rw [ite_eq_left full] at run
    exact run
  · rw [ite_eq_right full] at run
    exact ⟨none,fun iso => full (settled_all hr done iso),run⟩

end GI.Graph.Greedy
