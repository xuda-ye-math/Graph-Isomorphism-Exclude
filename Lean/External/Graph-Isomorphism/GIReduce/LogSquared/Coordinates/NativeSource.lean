module

public import GIReduce.LogSquared.Coordinates.NativeCost
public import GIReduce.Bound.Enumeration.Source.Active

@[expose] public section

/-!
# The original permutation source pays for every retained whole copy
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

def sourcePower :=
  (4*GI.CFSG.Scale.outerPower*(257+GI.CFSG.Scale.outerPower))*LocalBudget.exponent

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)

include S hπ in
theorem source_cost {I : Type} [Fintype I] (f : I ↪ C.activeSlots)
    (hi : ∀ x, ¬compress C (f x)) (hr : ∀ x, (moving C O c main).rows (f x) = none) :
    (∏ x, (restriction C (f x) O).index) * 2^(∑ x, weightAt C (f x) O) ≤
      Nat.card X ^ sourcePower := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, sourcePower, pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left (C.active_index S π hπ main.factors) LocalBudget.exponent)
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod_of_injOn₀ f f.injective.injOn (Finset.subset_univ _)
    (fun x _ => copy_cost C (f x) c main O (hi x) (hr x)) (fun _ _ => Nat.zero_le _) ?_
  intro x _ _
  have ht : 2 ≤ minIndex (C.movingType x) := (embeds_minIndex _).two_le
  exact Nat.one_le_pow _ _ (show 0 < minIndex (C.movingType x) by omega)

abbrev Whole := {x : C.activeSlots // ¬compress C x ∧ (moving C O c main).rows x = none}

include S hπ in
theorem whole_cost [Fintype (Whole C c main O)] :
    (∏ x : Whole C c main O, (restriction C x.val O).index) *
      2^(∑ x : Whole C c main O, weightAt C x.val O) ≤ Nat.card X ^ sourcePower :=
  source_cost C c main O S π hπ (Function.Embedding.subtype _)
    (fun x => x.property.1) (fun x => x.property.2)

end Native
end

end GI.LogSquared.Coordinates

