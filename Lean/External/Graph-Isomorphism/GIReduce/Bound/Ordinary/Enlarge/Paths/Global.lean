module

public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Paths.Growth

@[expose] public section

/-!
# Full ordinary packet size in the original measure

No valid execution tree is needed to bound a chain of structural
requests. The path rank bounds the number of constant-factor growth
steps. The sparse factor enters once at the start of the chain.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound

variable {d a : ℕ} {j u : Internal d} (F : Frame j) (H : Frame u)


set_option exponentiation.threshold 1024

noncomputable def coverPower (a : ℕ) : Monomial := ⟨sparseExponent a 0,19*GI.Bound.HeightScale.rankPower+3⟩

noncomputable def packetPower (a : ℕ) := (Monomial.mk 0 1).plus ((Monomial.mk 0 5).substitute (coverPower a))

theorem span_initial (a : ℕ) :
    F.spanCost a ≤ (Scales.mk d).P ^ sparseExponent a 0 * j.measure^3 := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have h1 : j.degree + 2 ≤ j.measure^2 := by
    apply (Nat.add_le_add j.degree_le_measure h2).trans
    rw [← two_mul,pow_two]
    exact Nat.mul_le_mul_right _ h2
  have h0 := F.taskMass_degree.trans (Nat.pow_le_pow_left j.degree_le_measure 2)
  let p := (Scales.mk d).P ^ sparseExponent a 0
  have hp : 0 < p := pow_pos (Scales.mk d).P_pos _
  change j.degree + 2 + p * F.taskMass ≤ p * j.measure^3
  apply (Nat.add_le_add (h1.trans (Nat.le_mul_of_pos_left _ hp)) (Nat.mul_le_mul_left p h0)).trans
  rw [← Nat.mul_add,← two_mul,pow_succ' j.measure 2]
  exact Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ h2)

namespace OrdinaryPath

variable {F H} {n : ℕ} (h : F.OrdinaryPath a H n)
  (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

include h main estimates

theorem height : n ≤ GI.Bound.HeightScale.rankPower * Nat.log 2 j.measure :=
  (Nat.le_add_right _ _).trans (h.length.trans ((Nat.le_succ _).trans
    (F.taskLabel_rank main estimates)))

theorem factor : (2^19)^n ≤ j.measure^(19*GI.Bound.HeightScale.rankPower) := by
  have hj := (by decide : 0 < 16).trans_le j.min_measure
  apply (Nat.pow_le_pow_right (by decide : 0 < 2^19) (h.height main estimates)).trans
  rw [← Nat.pow_mul,← Nat.mul_assoc,Nat.mul_comm _ (Nat.log 2 j.measure),Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hj.ne') _

theorem span : H.spanCost a ≤ (coverPower a).eval (Scales.mk d).P j.measure := by
  apply h.growth.trans
  apply (Nat.mul_le_mul (h.factor main estimates) (F.span_initial a)).trans
  rw [coverPower,Monomial.eval,Nat.pow_add,mul_left_comm]
  
theorem full_degree : u.degree ≤ (coverPower a).eval (Scales.mk d).P j.measure :=
  (Nat.le_add_right _ _).trans ((H.domain_le_span a).trans (h.span main estimates))

theorem full_measure : u.measure ≤ (packetPower a).eval (Scales.mk d).P j.measure := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  apply h.measure.trans
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos h2)
  rw [Monomial.substitute_eval]
  simp only [Monomial.eval,pow_zero,pow_one,one_mul]
  exact Nat.add_le_add le_rfl (Nat.pow_le_pow_left (h.span main estimates) _)

theorem mass : H.taskMass ≤ (coverPower a).eval (Scales.mk d).P j.measure :=
  (H.mass_le_span a).trans (h.span main estimates)

end OrdinaryPath

end GI.Faithful.Ordinary.Frame
