module

public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Initial

@[expose] public section

/-!
# Uniform bounds over arbitrary returns

Every primitive top extension, compressed permutation packet and
current local order is bounded at the original input. The initial
task itself need not be compressed.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

set_option exponentiation.threshold 1024

abbrev Reached (R : Frame j) (e : ℕ) (y : State) :=
  Path d (factor d e) (ordinary R) y

def packet (e : ℕ) := (Monomial.mk 0 5).substitute (power e)

theorem packet_original (d N e : ℕ) : N ≤ (packet e).eval (Scales.mk d).P N := by
  apply le_trans _ (Nat.le_mul_of_pos_left _ (pow_pos (Scales.mk d).P_pos _))
  exact Nat.le_self_pow (show (GI.CFSG.Scale.mixedBits*(2*GI.Bound.HeightScale.rankPower)+7)*5 ≠ (0:ℕ) by omega) _

theorem sparse_le (d : ℕ) (he : sparseExponent a 0 ≤ e) :
    (Scales.mk d).P ^ sparseExponent a 0 ≤ factor d e :=
  Nat.pow_le_pow_right (Scales.mk d).P_pos he

namespace Reached

variable {y : State} (h : Reached R e y)
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
include h models estimates

theorem full_cost : y.cost (factor d e) ≤ (power e).eval (Scales.mk d).P j.measure :=
  (h.cost (factor_pos d e)).trans (initial_allowance R e models estimates)

theorem full_degree : y.cover + 2 ≤ (power e).eval (Scales.mk d).P j.measure :=
  (y.size_le _).trans (full_cost h models estimates)

theorem full_mass : y.mass ≤ (power e).eval (Scales.mk d).P j.measure :=
  (y.mass_le _ (factor_pos d e)).trans ((y.weight_le _).trans (full_cost h models estimates))

theorem full_volume : y.volume ≤ (power e).eval (Scales.mk d).P j.measure :=
  (y.volume_le _).trans (full_cost h models estimates)

theorem current :
    CurrentTop.Trace (power e) d j.measure R.taskLabel R.topLog y.label y.topLog :=
  h.trace (factor_pos d e) (initial_allowance R e models estimates)

omit h in
theorem full_measure (k : Reached R e (ordinary F)) (hc : u.measure ≤ j.measure ∨ u.Compact) :
    u.measure ≤ (packet e).eval (Scales.mk d).P j.measure := by
  rcases hc with h₀ | h₀
  · exact h₀.trans (packet_original d _ _)
  rw [packet,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
  exact (u.compressed_size h₀).trans (Nat.pow_le_pow_left (full_degree k models estimates) _)

omit h in
theorem retained (k : Reached R e (ordinary F)) :
    F.localRecord.parts.sum ≤ (power e).eval (Scales.mk d).P j.measure :=
  (ordinary_retained F).trans (full_volume k models estimates)

end Reached

end Mixed

end GI.Faithful.Ordinary.Frame
