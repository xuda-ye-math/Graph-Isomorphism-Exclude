module

public import Isomorphism.Quartic.Graph.Kernel
public import Isomorphism.Quartic.Graph.Fixed
public import Isomorphism.First.Quartic.Large.Stack

@[expose] public section

/-!
# One quartic graph program from two synchronous blocks

The first block solves adjusted tables at the universal radical.
The second block handles a large faithful candidate. The graph program,
including its small-input branch, is fixed by these two finite pieces of
syntax and the register reserve. Its proof uses no simple-group models.
-/

noncomputable section

namespace GI.Quartic.Table

open GI.Graph.FirstPlans.Frame GI.Graph.Rooted GI.Tables GI.Bound

def blocksProgram (k : ℕ) (adjusted large : RAM.Block) : RAM.Program :=
  projectedProgram (kernelCode k adjusted) (Large.program k large)

section

variable {k : ℕ} {r : Rates} {M : Orbits.Services r 10}
    (hk : 65 ≤ k) (hm : ∀ d hd, (M d hd).Correct)
    (q : Prices) (hq : ∀ d hd, Metered (Orbits.reductions M d hd) q)
    (X : Layers.AdjustedBlock 40 k M)

theorem tables_correct (d : ℕ) (hd : 5 ≤ d) (hc : (M d hd).Correct) :
    (Orbits.reductions M d hd).Correct :=
  (M d hd).reduction_correct _ hc

def linked (I : Intersections k) : PayloadImplementation (channel 40 le_rfl) :=
  service q (fun d hd => tables_correct d hd (hm d hd)) hq (kernel hk hm X) I

theorem linked_program (I : Intersections k) :
    (linked hk hm q hq X I).program = pairedProgram (kernelCode k X.code) I.program := by
  change pairedProgram (kernel hk hm X).code I.program = _
  rw [kernel_code]

variable {p : Faithful.Parameters} {S : ∀ d, 5 ≤ d → Expansion p d}
    (E : Large.Algorithm k S) (e : ℕ)
    (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced)

theorem blocks_bound :
    let A := linked hk hm q hq X (E.intersections e correct priced)
    let C := Graph.Controller.localCoefficient (coefficient (deg := 40) le_rfl) A.C A.b *
      2 ^ (A.a * 5 ^ 4)
    let b := Graph.Controller.publicExponent (exponent (deg := 40) le_rfl) A.b
    let code := blocksProgram k X.code E.code
    0 < C ∧ (∀ n d, OnOrder code n d (QuarticBudget C A.a b n d)) ∧
      ∀ K n d : ℕ, d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) →
        OnOrder code n d (C * (n + 2) ^ (2 * (A.a * K) + b)) := by
  let I := E.intersections e correct priced
  have h := payload_bound (linked hk hm q hq X I)
  dsimp only at h
  rw [linked_program] at h
  exact h

end

variable (r : Rates) {k : ℕ} (hk : 65 ≤ k)
    (X : Layers.AdjustedBlock 40 k (primitive r))
    {p : Faithful.Parameters} {S : ∀ d, 5 ≤ d → Expansion p d}
    (E : Large.Algorithm k S) (e : ℕ)
    (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced)

include hk X E e correct priced in
theorem uniform_of_blocks : UniformQuarticGI := by
  obtain ⟨pos, run, _⟩ := blocks_bound hk (primitive_correct r) (Fixed.Quartic.prices r)
    (reduction_metered r) X E e correct priced
  exact ⟨blocksProgram k X.code E.code, _, _, _, pos, run⟩

end GI.Quartic.Table
