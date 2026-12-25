module

public import GIModel.LogSquared
public import GITheory.FPT.Classification
public import Isomorphism.LogSquared.Receipt
public import Isomorphism.LogSquared.Range
public import GIReduce.LogSquared.Explicit.Program
import Integration.LogSquared.StringProvider
import Integration.LogSquared.Heavy

/-!
# Graph isomorphism and explicit transport at squared-logarithm cost

The graph algorithm uses the same machine for every order, degree promise
and input. Its negative answer also contains the two automorphism groups.
The second program serves the three transport requests on explicit actions.
-/

set_option autoImplicit false
namespace GI

private theorem complete (h : GI.CFSG) :
    (∃ p a b, FullBound p a b ∧ LogSquared.Measured p a b) ∧
    LogSquared.Explicit.Uniform := by
  obtain ⟨_,_,win⟩ := Faithful.Window.HJ.provider
  exact LogSquared.Wide.Wire.native_programs h win

/-- One machine at the promised degree and at the actual maximum row length.
The latter statement opens its evaluator and charges both input and output. -/
public theorem log_squared_full_joint_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        FullAnswers p G H input (LogSquaredBudget a b n d)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
        Presents r G → Presents s H →
        let w := encodeInput r s
        let limit := LogSquaredBudget a b n (actualDegree r s)
        ∃ (c : ℕ) (final : RAM.State) (z : FullReply n),
          RAM.run limit ⟨[p], RAM.State.initial w⟩ = some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          final.reg 1 = (Codec.fullReply n).put z ∧ FullCorrect G H z) :=
  (complete h).1

/-- Check the bound a second time by counting transitions, data bits and
address bits separately, for exactly the same program and exponents. -/
public theorem log_squared_recount_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      FullBound p a b ∧ LogSquared.Measured p a b ∧
      LogSquared.Recount.Recounted p a b ∧
      LogSquared.Recount.Receipt p (fun n d => 2^(a*(Nat.clog 2 (d+2))^2) * (n+2)^b) := by
  obtain ⟨p,a,b,hp,hm⟩ := (complete h).1
  exact ⟨p,a,b,hp,hm,(LogSquared.Recount.recount_iff p a b).mp hp,
    LogSquared.Recount.squared hp⟩

/-- The very same graph program satisfies the advertised bound for positive
degrees. For every real C it has a polynomial bound throughout the range
d ≤ 2^(C √(log₂ n)), including degree zero. -/
public theorem log_squared_ranges_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      FullBound p a b ∧ LogSquared.Measured p a b ∧
      LogSquared.Advertised p a b ∧ LogSquared.PolynomialWindow p a b ∧
      LogSquared.ShiftedWindow p a b ∧ LogSquared.Unrestricted p a b := by
  obtain ⟨p,a,b,hp,hm⟩ := (complete h).1
  obtain ⟨external,window⟩ := LogSquared.ranges hp
  exact ⟨p,a,b,hp,hm,external,window,LogSquared.consequences hp⟩

/-- The composition-factor promise is on the quotient alone. The output
describes the entire preimage in the presented permutation group. -/
public theorem log_squared_explicit_of_cfsg (h : GI.CFSG) :
    LogSquared.Explicit.Uniform :=
  (complete h).2

end GI
