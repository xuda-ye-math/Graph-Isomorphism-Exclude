module

public import Isomorphism.SingleExponential.Budget
public import Isomorphism.Enumeration.Evaluator

@[expose] public section

/-!
# Execution on the ordered graph presentations

The wire and the permutation labels are shared with the enumeration
theorem. The interpreter uses the measured row maximum as fuel input
to its time bound. The program sees the encoded graphs alone.
-/

namespace GI.SingleExponentialEvaluator

open EnumerationEvaluator (wire labels wire_eq)

private theorem negative_iff {n : ℕ} {G H : SimpleGraph (Fin n)} :
    Correct G H none ↔ ∀ σ : Equiv.Perm (Fin n), ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) := by
  constructor
  · intro no σ eqv
    exact no ⟨isoOfCorrect (σ := σ) eqv⟩
  · rintro no ⟨e⟩
    exact no e.toEquiv (correct_of_iso e)

/-- Equivalence holds pointwise, so neither the program nor either
exponent can depend on the order, the degree, or the presentation. -/
theorem pointwise_iff (p : RAM.Program) (a b : ℕ) :
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (2 ^ (a * d) * (n + 2) ^ b)) ↔
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
      (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
      (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
      let w := wire r s
      let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
      let limit := 2 ^ (a * d) * (n + 2) ^ b
      ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
          some (c, final) ∧
        w.length + c + (final.reg 1).length ≤ limit ∧
        ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
            ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
          ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
            ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) := by
  have rows := SingleExponential.iff_actual_rows p 1 a b
  simp only [SingleExponentialBudget, Nat.one_mul] at rows
  rw [rows]
  constructor
  · intro h n G H r s hr hs
    obtain ⟨ans, ok, c, final, halt, hout, cost⟩ := h n G H r s hr hs
    dsimp only
    rw [wire_eq]
    refine ⟨c, final, halt.run_eq _ ?_, ?_, ?_⟩
    · exact le_trans ((Nat.le_add_left c _).trans (Nat.le_add_right _ _)) cost
    · rw [hout]
      exact cost
    · cases ans with
      | none => exact Or.inl ⟨hout, negative_iff.mp ok⟩
      | some σ => exact Or.inr ⟨σ, hout, ok⟩
  · intro h n G H r s hr hs
    obtain ⟨c, final, run, cost, out⟩ := h n G H r s hr hs
    rw [wire_eq] at run cost
    have halt := RAM.halts_of_run _ run
    rcases out with ⟨he, hne⟩ | ⟨σ, he, ok⟩
    · rw [he] at cost
      exact ⟨none, negative_iff.mpr hne, c, final, halt, he, cost⟩
    · rw [he] at cost
      exact ⟨some σ, ok, c, final, halt, he, cost⟩

/-- The left side is exactly the desired closed statement. Neither
direction of this equivalence uses classification. -/
theorem evaluator_iff :
    (∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b)) ↔
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d) * (n + 2) ^ b
        ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) := by
  exact exists_congr fun p => exists_congr fun a => exists_congr fun b => pointwise_iff p a b

end GI.SingleExponentialEvaluator

namespace GI

open EnumerationEvaluator (wire labels)

/-- The same program and both exponents work for every common degree
bound and for direct execution on the two ordered adjacency lists. -/
theorem UniformSingleExponentialGI.joint (h : UniformSingleExponentialGI) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d) * (n + 2) ^ b
        ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) :=
  h.normalized.elim fun p ha =>
    ha.elim fun a hb => hb.elim fun b answers =>
      ⟨p, a, b, answers, (SingleExponentialEvaluator.pointwise_iff p a b).mp answers⟩

end GI
