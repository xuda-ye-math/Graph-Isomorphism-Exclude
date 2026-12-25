module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Assembly
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Chief

@[expose] public section

/-!
# Chief tables with an unrestricted permutation kernel

Only the faithful linear image supplies the composition factor
bound. The table entries, the stabilizer generators, and the
compressed answers all remain in the original cover.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Bound.CurrentTop

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

section Field

variable [Nontrivial N.V] (E : Type) [Field E] [Finite E] [Algebra N.powerBase.K E]
    (he : finrank N.powerBase.K E = N.action.weight)

def relativeOver [DecidableEq P] (hd : 5 ≤ d) (main : GI.CFSG.Factors) :
    {T : Coordinate.LocalTable N (20282 * eta d) N.dimension //
      N.action.left.ker ≤ T.plan.chart.labels.toPerm.ker} := by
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
  refine Join.Quartic.relative (π := C.activePerm) (C.refined E) (C.refinedLines E he)
    e hℓ hf C.invisible_perm C.simple C.positive ?_ (C.relative_order E main)
  intro i
  rw [finrank_pi,Fintype.card_fin]
  exact (C.refinement_degree i).1

end Field

variable [DecidableEq P] (hd : 5 ≤ d) (main : GI.CFSG.Factors)

def relativeData :
    {T : Coordinate.LocalTable N (20282 * eta d) N.dimension //
      N.action.left.ker ≤ T.plan.chart.labels.toPerm.ker} := by
  have := C.nontrivial
  letI : CharP N.powerBase.K p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) N.powerBase.K).injective p
  letI : NeZero N.action.weight :=
    ⟨(N.action.weight_pos (N.commutant_field C.simple C.positive)).ne'⟩
  exact C.relativeOver (FiniteField.Extension N.powerBase.K p N.action.weight)
    (FiniteField.finrank_extension N.powerBase.K p N.action.weight) hd main

def relativeTable : Coordinate.LocalTable N (20282 * eta d) N.dimension :=
  (C.relativeData hd main).val

theorem relativeTable_fixed :
    N.action.left.ker ≤ (C.relativeTable hd main).plan.chart.labels.toPerm.ker :=
  (C.relativeData hd main).property

end GI.Vector.Affine.Frame.Chief
