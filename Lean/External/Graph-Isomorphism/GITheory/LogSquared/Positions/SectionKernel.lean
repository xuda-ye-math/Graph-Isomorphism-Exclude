module

public import GITheory.LogSquared.Positions.SectionAction

@[expose] public section

/-!
# A perfect simple quotient survives on one of the two sections
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V H T : Type} [Field E] [AddCommGroup V] [Module E V] [Group H]
    [Group T] (ρ : LinearRight E H V) (p : H →* T)
variable (U : Submodule E V) (hU : ρ.Stable U)

def common : Subgroup H :=
  (onSubspace ρ U hU).vectors.toPerm.ker ⊓ (ρ.quotient U hU).vectors.toPerm.ker

theorem swap {x y : H} (hx : x ∈ common ρ U hU) (hy : y ∈ common ρ U hU) (v : V) :
    ρ.act (x*y) v = ρ.act (y*x) v := by
  have e := trivial_on_subspace ρ U hU hy.1 _ (trivial_on_quotient ρ U hU hx.2 v)
  have f := trivial_on_subspace ρ U hU hx.1 _ (trivial_on_quotient ρ U hU hy.2 v)
  rw [map_sub] at e f
  rw [ρ.act_mul,ρ.act_mul,sub_eq_iff_eq_add.mp e,sub_eq_iff_eq_add.mp f]
  abel

open scoped commutatorElement

theorem bracket : ⁅common ρ U hU,common ρ U hU⁆ ≤ ρ.vectors.toPerm.ker := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  apply (ker_iff ρ _).mpr
  intro v
  rw [commutatorElement_def,mul_assoc (x*y),← mul_inv_rev,ρ.act_mul,
    swap ρ U hU hx hy,← ρ.act_mul,mul_inv_cancel,ρ.act_one]

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem survives (hp : Function.Surjective p) (hk : ρ.vectors.toPerm.ker ≤ p.ker) :
    (onSubspace ρ U hU).vectors.toPerm.ker ≤ p.ker ∨
    (ρ.quotient U hU).vectors.toPerm.ker ≤ p.ker := by
  by_contra! h
  have htop : (common ρ U hU).map p = ⊤ :=
    Simple.map_inf p _ _ (Simple.map_ker_eq_top p hp _ h.1) (Simple.map_ker_eq_top p hp _ h.2)
  have e := (Subgroup.map_eq_bot_iff _).mpr ((bracket ρ U hU).trans hk)
  rw [Subgroup.map_commutator,htop,← commutator_def,Group.IsPerfect.commutator_eq_top] at e
  exact top_ne_bot e

end Test

end GI.LogSquared.Positions
end

