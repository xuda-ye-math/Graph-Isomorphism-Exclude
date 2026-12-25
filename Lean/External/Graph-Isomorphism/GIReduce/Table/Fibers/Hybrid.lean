module

public import GIReduce.Table.Fibers.Price

@[expose] public section

/-!
# A bounded elementary attempt followed by the structural reduction

The controller tries successive orbit stabilizers. Only an actual overflow
calls T2. The amount already spent is retained in both outcomes.
-/

namespace GI.Graph.Payload

open GI.Faithful GI.Tables GI.Bound

variable (w : Payload) {d k : ℕ}

/-- A useful stand-alone guarantee with no table or group service. -/
theorem bounded_of_multiplicity (d e : ℕ) (h : w.Multiplicity (k + 1)) :
    ∃ l, w.bounded d k = some l ∧ listGroup l = w.answer ∧
      l.length ≤ (w.p + w.x) ^ 2 ∧
      w.boundedCost d k e ≤ Budget 1 (boundedWork k e).param
        (4 * (boundedWork k e).size) w.encode.length d := by
  obtain ⟨l, hl⟩ := w.bounded_success (w.binomial_of_multiplicity d h)
  have hs := w.bounded_spec hl
  exact ⟨l, hl, hs.1, hs.2, w.bounded_budget _ _ _⟩

def boundedGenerators (d k : ℕ) (h : w.BinomialBound d k) : Generators w.answer :=
  let he : (w.bounded d k).isSome := Option.isSome_iff_exists.mpr (w.bounded_success h)
  asGenerators w.answer _ (w.bounded_spec (Option.some_get he).symm).1

variable {p : Parameters} {r : Rates} (h : GammaHat d w.baseGroup)
    (T : Reduction r d) (S : Services p d)

def hybrid (k : ℕ) : List (PermPair w.p w.x) × ℕ :=
  let charge := w.boundedCost d k r.operation
  match w.bounded d k with
  | some l => (l, charge)
  | none =>
    let z := w.viaTables h T S
    (z.1, charge + z.2)

theorem no_structural_call (he : w.BinomialBound d k) :
    ∃ l, w.hybrid h T S k = (l, w.boundedCost d k r.operation) ∧ listGroup l = w.answer := by
  obtain ⟨l, hl⟩ := w.bounded_success he
  exact ⟨l, by simp only [hybrid, hl], (w.bounded_spec hl).1⟩

theorem hybrid_exact (k : ℕ) (ht : T.Correct) (hc : S.Correct) :
    listGroup (w.hybrid h T S k).1 = w.answer ∧
      (w.hybrid h T S k).1.length ≤ (w.p + w.x) ^ 2 := by
  unfold hybrid
  split
  · exact w.bounded_spec ‹_›
  · exact ⟨w.viaTables_exact h T S ht hc, w.viaTables_length h T S ht hc⟩

def hybridWork (p : Parameters) (r : Rates) (k : ℕ) :=
  (boundedWork k r.operation).plus (r.viaWork p)

theorem hybrid_price (k : ℕ) (hd : 5 ≤ d) (ht : T.Priced) (hc : S.Correct) (hp : S.Priced) :
    (w.hybrid h T S k).2 ≤ (hybridWork p r k).eval (Scales.mk d).F w.size := by
  have hw : 2 ≤ w.size := le_trans (by decide) w.min_size
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hw)
  unfold hybrid
  split
  · exact le_trans (w.bounded_price _ _ _) (Nat.le_add_right _ _)
  · exact Nat.add_le_add (w.bounded_price _ _ _) (w.viaTables_cost h T S hd ht hc hp)

theorem hybrid_budget (k : ℕ) (hd : 5 ≤ d) (ht : T.Priced) (hc : S.Correct) (hp : S.Priced) :
    (w.hybrid h T S k).2 ≤ Budget 1 (hybridWork p r k).param
      (4 * (hybridWork p r k).size) w.encode.length d :=
  w.to_budget (w.hybrid_price h T S k hd ht hc hp)

end GI.Graph.Payload
