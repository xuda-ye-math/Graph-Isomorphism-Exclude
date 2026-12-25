module

public import Isomorphism.LogSquared.LeafRAM.Root
public import GIReduce.Bound.Enumeration.Source.Active
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # The source estimate on every original slot of a computed leaf -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay.Root

open GI.Vector.Source GI.Simple GI.Vector.Affine.Frame.Chief

/-- An absolute exponent. Each copy of a nonabelian simple group contributes
separately, even if its type also occurs on another chief layer. -/
def sourceExponent :=
  4 * GI.CFSG.Scale.outerPower * (257 + GI.CFSG.Scale.outerPower)

variable (x : Root) {H : Type} [Group H] {b : ℕ}

theorem source_index (h : GI.CFSG) (S : Origin H x.N.action)
    (π : H →* Equiv.Perm (Fin b)) (hπ : Function.Injective π) :
    ∏ i : x.chief.activeSlots, minIndex (x.chief.movingType i) ≤ b ^ sourceExponent := by
  let source := S.pull x.last.child.action x.last.embed x.last.project x.last.onto
    x.last.equivariant
  have bound := x.chief.active_index source π hπ h.factors
  rw [Nat.card_fin] at bound
  exact bound

/-- A numerical bound on the product implies the corresponding sum of
binary logarithms. Empty products and zero source degree are allowed. -/
theorem log_from_product {I : Type} [Fintype I] (v : I → ℕ) (e : ℕ)
    (positive : ∀ i, 0 < v i) (bound : ∏ i, v i ≤ b ^ e) :
    ∑ i, Real.logb 2 (v i) ≤ (e : ℝ) * Real.logb 2 (b + 2 : ℝ) := by
  rw [← Real.logb_prod Finset.univ (fun i => (v i : ℝ))
    (fun i _ => (Nat.cast_pos.mpr (positive i)).ne'), ← Real.logb_pow]
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (positive i)
  · have hn : ∏ i, v i ≤ (b + 2) ^ e :=
      bound.trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hn

theorem source_log (h : GI.CFSG) (S : Origin H x.N.action)
    (π : H →* Equiv.Perm (Fin b)) (hπ : Function.Injective π) :
    ∑ i : x.chief.activeSlots, Real.logb 2 (minIndex (x.chief.movingType i)) ≤
      (sourceExponent : ℝ) * Real.logb 2 (b + 2 : ℝ) := by
  apply log_from_product _ _ _ (x.source_index h S π hπ)
  intro i
  exact lt_of_lt_of_le (by decide : 0 < 2) two_le_minIndex

end GI.LogSquared.Wide.Wire.LeafPlay.Root
end
