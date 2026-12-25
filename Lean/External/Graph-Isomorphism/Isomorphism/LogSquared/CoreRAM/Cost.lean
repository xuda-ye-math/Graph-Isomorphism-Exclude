module

public import Isomorphism.LogSquared.CoreRAM.Fits

@[expose] public section

/-!
# Uniformly pricing the block in the original ordinary input measure

The polynomial of the word transformation is fixed before the instances.
The rate below covers the padded execution even on a branch that
terminates earlier in the semantic trace.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM

open GI.Quartic.Large.Linear.Jobs GI.Faithful GI.LogSquared.Wide
open Wide.Track

theorem pay (e a b : ℕ) :
    ∃ t, ∀ {d : ℕ} (j : Internal d) (q : Transport.Query),
      Transport.Fits q ((VectorEntry.size j e)^12) →
      LogSquaredBudget a b q.word.length d ≤ Cost.workFee j t := by
  obtain ⟨C,k,hC⟩ := Transport.Fits.packet_poly
  let m := Track.Child.sizePower e * 10 * 39 * 12
  let u := 0+(m+0)*k+0
  let v := C+(m+1+1)*k+2+1
  refine ⟨max (a+u*b) (0+v*b),?_⟩
  intro d j q h
  have hs : (VectorEntry.size j e)^12 ≤ LogSquaredBudget m m j.measure d :=
    LogSquaredBudget.power (LogSquaredBudget.power (LogSquaredBudget.power
      (Cost.extent_paid j e) 10) 39) 12
  have hw := h.length.trans (hC _)
  have hw' := hw.trans (LogSquaredBudget.product (LogSquaredBudget.constant C j.measure d)
    (LogSquaredBudget.power (LogSquaredBudget.sum hs (LogSquaredBudget.constant 1 _ _)) k))
  have hw'' : q.word.length + 2 ≤ LogSquaredBudget u v j.measure d :=
    LogSquaredBudget.sum hw' (LogSquaredBudget.constant 2 _ _)
  have hp : (Scales.mk d).P ^ a ≤ LogSquaredBudget a 0 j.measure d := by
    rw [LogSquaredBudget.scale,pow_zero,mul_one]
  rw [LogSquaredBudget.scale]
  exact (LogSquaredBudget.product hp (LogSquaredBudget.power hw'' b)).trans
    (Cost.embed (le_max_left _ _) (le_max_right _ _))

end GI.LogSquared.CoreRAM
end
