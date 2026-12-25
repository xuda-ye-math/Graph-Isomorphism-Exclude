module

public import Isomorphism.SingleExponential.Projection.Installed
public import Isomorphism.SingleExponential.Evaluator
public import Isomorphism.SingleExponential.Consequences

@[expose] public section

/-!
# Graph isomorphism with a single-exponential dependence on the degree

The component comparison and the physical subspace solver were fixed
before invoking classification. The graph program receives just the
two adjacency lists. Its bit budget accounts for reading the input,
executing the program and writing the full answer, including a permutation
when the graphs are isomorphic.
-/

set_option autoImplicit false

namespace GI

open SingleExponential

/-- Internal classification estimates suffice for this fixed solver. -/
theorem single_exponential_of_factors (h : CFSG.Factors) : UniformSingleExponentialGI :=
  of_physical_auxiliary h installedSolver installedSolver_physical

/-- The sole external premise is the covering direction of classification. -/
theorem single_exponential_of_cfsg (h : GI.CFSG) : UniformSingleExponentialGI :=
  single_exponential_of_factors h.factors

/-- A promised upper bound is used only in the estimate. -/
theorem single_exponential_explicit_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b) :=
  (single_exponential_of_cfsg h).normalized

open EnumerationEvaluator

/-- Direct interpretation on unsorted, duplicate-free adjacency lists. -/
theorem single_exponential_run_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length)
                     (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d) * (n + 2) ^ b
        ∃ c final, RAM.run limit
            ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n),
              final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) :=
  SingleExponentialEvaluator.evaluator_iff.mp (single_exponential_explicit_of_cfsg h)

/-- The same program and the same two exponents work in both formulations. -/
theorem single_exponential_joint_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length)
                     (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d) * (n + 2) ^ b
        ∃ c final, RAM.run limit
            ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n),
              final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) :=
  (single_exponential_of_cfsg h).joint

/-- The same machine also meets the enumeration bound and handles every
fixed logarithmic degree range in polynomial time. -/
theorem single_exponential_regression_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ), ∀ n d,
      OnOrder p n d (2 ^ (a * d) * (n + 2) ^ b) ∧
      OnOrder p n d (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b) ∧
      ∀ K, d ≤ K * Nat.clog 2 (n + 2) →
        OnOrder p n d ((n + 2) ^ (a * (2 * K) + b)) :=
  (single_exponential_of_cfsg h).regression

end GI
