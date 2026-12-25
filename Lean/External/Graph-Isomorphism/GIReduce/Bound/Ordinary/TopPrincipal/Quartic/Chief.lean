module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Table
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Order
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Common

@[expose] public section

/-!
# Homogeneous transport from a certified chief series

Refine all active perfect factors. Inactive and elementary layers
contribute line coordinates over one common field. Its degree over
the prime field is the original dimension. Build every local action
from the generators of the slot stabilizer on the original cover.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Bound.CurrentTop

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

section Field

variable [Nontrivial N.V] (E : Type) [Field E] [Finite E] [Algebra N.powerBase.K E]
    (he : finrank N.powerBase.K E = N.action.weight)

def refinedLines (j : C.otherSlots) :
    LineBasis (projectiveFour (Join.line (π := C.activePerm) (C.refined E) j).toProjectiveRight) :=
  Classical.choice (C.native_lines j.val (C.other_abelian j) E (by rw [he]) _
    (fun g => C.refinement.other E g j))

def tableOver [DecidableEq P] (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (hg : GammaHat d N.G) : Coordinate.LocalTable N (20282 * eta d) N.dimension := by
  letI : Algebra (ZMod p) E :=
    ((algebraMap N.powerBase.K E).comp (algebraMap (ZMod p) N.powerBase.K)).toAlgebra
  letI : IsScalarTower (ZMod p) N.powerBase.K E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hdim : finrank (ZMod p) E = N.dimension := by
    rw [← finrank_mul_finrank (ZMod p) N.powerBase.K,he,
      ← N.powerBase_dimension (N.commutant_field C.simple C.positive)]
    exact N.powerBase.dim_mul
  let e := finBasisOfFinrankEq (ZMod p) E hdim
  letI : DecidableEq E := fun x y =>
    decidable_of_iff (e.equivFun x = e.equivFun y) e.equivFun.injective.eq_iff
  have hℓ : 0 < 20282 * eta d :=
    Nat.mul_pos (by decide) ((by decide : 0 < 7).trans_le (Abelian.Realize.eta_seven hd))
  have hf : d.factorial ≤ 2 ^ (20282 * eta d) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide)
      ((le_max_right _ _ : Nat.clog 2 d.factorial ≤ eta d).trans
        (Nat.le_mul_of_pos_left _ (by decide))))
  refine Join.Quartic.table (π := C.activePerm) (C.refined E) (C.refinedLines E he)
    e hℓ hf hg C.simple C.positive ?_ (C.refined_order E main hg)
  intro i
  rw [finrank_pi,Fintype.card_fin]
  exact (C.refinement_degree i).1

end Field

/-- The all-local table uses the complete chief series on this frame.
Its rows are exact fourth-power coordinates, and its replies are
compressed on the original faithful domain. -/
def quarticTable [DecidableEq P] (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (hg : GammaHat d N.G) : Coordinate.LocalTable N (20282 * eta d) N.dimension := by
  have := C.nontrivial
  letI : CharP N.powerBase.K p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) N.powerBase.K).injective p
  letI : NeZero N.action.weight :=
    ⟨(N.action.weight_pos (N.commutant_field C.simple C.positive)).ne'⟩
  exact C.tableOver (FiniteField.Extension N.powerBase.K p N.action.weight)
    (FiniteField.finrank_extension N.powerBase.K p N.action.weight) hd main hg

end GI.Vector.Affine.Frame.Chief
