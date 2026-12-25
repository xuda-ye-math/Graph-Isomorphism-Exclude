module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.State

@[expose] public section

/-!
# Transfers to smaller homogeneous blocks

A vector child can keep its old top and the whole untrimmed
cover. Its charged dimension is the dimension of one simple
block, with a factor of at least two saved at each such edge.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Mixed.Vector

open GI.Tasks GI.Height GI.Bound GI.Simple GI.Abelian.Preliminary

variable {K J : Type} [Group K] [Finite K] [Group J] [Finite J]
    {P Q : Type} [Finite P] [Finite Q] {p u b w n t d A : ℕ}

variable {v : ℕ} (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

include models estimates in
theorem transfer (h : IsSection K J) (ho : Nat.card Q ≤ Nat.card P)
    (hb : 2 ≤ b) (hv : 0 < v) (hs : b*v ≤ u) :
    Edge d A (state K P p u w n t) (state J Q p v w n t) := by
  have hh := (Nat.mul_le_mul_right v hb).trans hs
  have hvu : v ≤ u := by omega
  have hp : 0 < u := hv.trans_le hvu
  exact .forward
    ⟨nonnegative J,section_potential models estimates h,hp,.inr ⟨rfl,hv,hh⟩⟩
    (section_log h) (Nat.clog_mono_right _ ho)
    ⟨Nat.mul_le_mul_right _ hvu,le_rfl,le_rfl,le_rfl⟩

include models estimates in
theorem block (h : IsSection K J) (hb : 2 ≤ b) (hu : b ≤ u) :
    Edge d A (state K P p u w n t) (state J P p (u/b) w n t) :=
  transfer models estimates h le_rfl hb (Nat.div_pos hu (by omega)) (Nat.mul_div_le _ _)

theorem block_mass (p b u : ℕ) : b * bits p (u/b) ≤ bits p u :=
  bits_scaled (Nat.mul_div_le _ _) p

theorem transfer_mass (h : b*v ≤ u) :
    (b:ℝ) * (state J Q p v w n t).mass ≤ (state K P p u w n t).mass := by
  change (b:ℝ) * (bits p v:ℝ) ≤ (bits p u:ℝ)
  exact_mod_cast bits_scaled h p

end GI.Faithful.Ordinary.Frame.Mixed.Vector
