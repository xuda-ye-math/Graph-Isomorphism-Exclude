module

public import GIReduce.LogSquared.Coordinates.WholeMotion

@[expose] public section

/-!
# Restricting local transitions inside any correlated acting group
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open GI.Simple
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open GI.Vector.Source

variable {B : Type} [Group B] (f : B →* N.G)

def allowed : Subgroup B :=
  TransitionIndex.subgroup ((wholeMotion C c main O).restrict f) (localLimit C O)

theorem preserves_kernel :
    (N.action.left.comp f).ker ≤ allowed C c main O f := by
  intro g hg
  have hg' : f g ∈ N.action.left.ker := hg
  intro j x hx
  have hf : C.activePerm (f g) x.val = x.val :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp (C.invisible_perm hg')) _
  let u := O.transitions.step j (f g) x.val hx
  have hu : u.val ∈ N.action.left.ker := by
    rw [show u.val = _ from O.step_val j (f g) x.val hx,hf]
    exact Subgroup.Normal.conj_mem _ hg' _
  have he : (C.movingAut (O.embed j)).rangeRestrict u = 1 :=
    Subtype.ext (C.movingAut_invisible (O.embed j) u hu)
  change (C.movingAut (O.embed j)).rangeRestrict u ∈ localLimit C O j
  rw [he]
  exact (localLimit C O j).one_mem

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)

include S hπ in
theorem allowed_cost [Fintype (Whole C c main O)] :
    (allowed C c main O f).index *
      2^(∑ x : Whole C c main O, localWeight C O (localKind C c main O x)) ≤
      Nat.card X ^ sourcePower := by
  apply (Nat.mul_le_mul_right _ (TransitionIndex.index_bound
    ((wholeMotion C c main O).restrict f) (localLimit C O))).trans
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, sourcePower, pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left (C.active_index S π hπ main.factors) LocalBudget.exponent)
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod_of_injOn₀ Subtype.val Subtype.val_injective.injOn
    (Finset.subset_univ _) (fun x _ => rep_cost C c main O x)
    (fun _ _ => Nat.zero_le _) ?_
  intro x _ _
  have ht : 2 ≤ minIndex (C.movingType x) := (embeds_minIndex _).two_le
  exact Nat.one_le_pow _ _ (show 0 < minIndex (C.movingType x) by omega)

end Native
end

end GI.LogSquared.Coordinates

