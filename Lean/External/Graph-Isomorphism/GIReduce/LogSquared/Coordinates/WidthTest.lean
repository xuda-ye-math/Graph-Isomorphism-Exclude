module

public import GIReduce.LogSquared.Coordinates.FixedSpan
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Width

@[expose] public section

/-! # An eligibility test using only one initial segment of each size -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.SingleExponential GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Affine Module
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    (hi : compress C i) (B : Finset (letters C i hi))

namespace Physical

variable [Nontrivial N.V]
theorem nonzero (hb : B.card = Nat.card (letters C i hi) ∨ B.card + 5 ≤ Nat.card (letters C i hi)) :
    Partial.projector N.coords.endomorphisms (kernelRows C i hi B) ≠ 0 ↔
      ∃ v, v ∉ Alternating.kernel (alternatingSlot C i hi).ρ B :=
  Partial.projector_nonzero (C.readActive i) (C.readActive_injective i) (C.readActive_mul i)
    N.coords.endomorphisms _ (C.readActive_zero i) _ (represents C i hi B hb)

theorem eligible {t : ℕ} (ht : t ≤ count C i hi) :
    (alternatingSlot C i hi).eligible t ↔
      (t = count C i hi ∨ t + 5 ≤ count C i hi) ∧
      2^t * (count C i hi).choose t ≤ (C.activeDegree i)^32 ∧
      Partial.projector N.coords.endomorphisms
        (kernelRows C i hi (Frame.Chief.firstLetters ht)) ≠ 0 := by
  let S := alternatingSlot C i hi
  let A : Finset S.Ω := Frame.Chief.firstLetters ht
  have hc : A.card = t := Frame.Chief.firstLetters_card ht
  have hn : Nat.card S.Ω = count C i hi := Nat.card_fin _
  have he := S.test A
  rw [hc,hn,← Alternating.proper_iff_line,finrank_pi,Fintype.card_fin] at he
  refine he.trans (and_congr_right fun h => and_congr_right fun _ => ?_)
  have hb : A.card = Nat.card S.Ω ∨ A.card + 5 ≤ Nat.card S.Ω := by rwa [hc,hn]
  exact (nonzero C i hi A hb).symm

end Physical

end GI.LogSquared.Coordinates.Native
end
