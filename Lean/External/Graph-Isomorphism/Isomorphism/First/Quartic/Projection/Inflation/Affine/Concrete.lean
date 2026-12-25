module

public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Realization
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Solver

@[expose] public section

/-!
# The concrete affine vector leaf

For the ordered procedures the only structural input here is finite simple
group classification. The index exponent is fixed before a program is
chosen. Neither the maximum degree nor the size of the instance enters
this choice.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Faithful GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable (main : GI.CFSG.Factors) (i : ℕ)

theorem principal_realized : LinearRoutine (linear main i) :=
  linear_realized main i Solvable.solver

theorem simple_realized : Simple (policy (linear main i) (nonlinear main i)) :=
  policy_simple _ _ (principal_realized main i) (nonlinear_realized main i)

def concrete (k : ℕ) :
    Linear.VectorLeaf k i
      (fun d => (policy (linear main i) (nonlinear main i) d).solver) (priced main i) :=
  complete _ _ (linear_priced main i) (principal_realized main i) (nonlinear_realized main i)

theorem concrete_quartic (k : ℕ) :
    ∃ (p : Program) (C a q : ℕ), ∀ z : Valid i,
      let out := z.answer (policy (linear main i) (nonlinear main i)) (priced main i)
      answers out = GI.Position.Equalizer.constrained (z.t.quotient z.B) {z.j} z.a ∧
      (∀ w, out = some w → w.generators.length ≤ (z.t.points + z.t.points)^2) ∧
      ∀ r : State, r.reg 26 = Codec.nat.put z.d → Clean k r →
        RunsTo p (r.set 0 z.input)
          (r.set 0 (ShortRead.Pullback.reply (Wreath.square z.t.faithful) out))
          (C*2^(a*z.d^4)*z.N^q) :=
  quartic (k := k) _ _ (linear_priced main i)
    (principal_realized main i) (nonlinear_realized main i)

end GI.RAM.QuarticProjection.Inflation.Affine
