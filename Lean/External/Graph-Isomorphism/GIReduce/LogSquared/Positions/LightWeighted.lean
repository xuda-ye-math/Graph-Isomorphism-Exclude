module

public import GIReduce.LogSquared.Positions.LightVisits
public import GIReduce.Vector.Execution.Effective
public import GIReduce.Vector.Execution.Cost

@[expose] public section

/-!
# The weighted transport input at degree u, with no position group promise
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι] {r : ℕ}
    (h : LinearLayout A w u r p) (s : List A.ambient)
    {S : Type} [Group S] (η : S →* D.lifted.ambient) (B : Short A w u r)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) (x y : V) (E : Choices D R x)
    (z : D.lifted.ambient) (J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤)
    (i : Ticket D R x B) (hi : i ∈ queries D R x B l hl)
    [DecidableEq F] {n : ℕ} (b : Basis (Fin n) F V)
open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms

variable [Finite S] (gs : List S) (hg : listGroup gs = ⊤)

open GI.Position.Batches.Mixed.Vector GI.Primitive GI.Position.BudgetTest

omit [DecidableEq X] [DecidableEq G] [Fintype ι] in
theorem height_local (j : ι) :
    height (max 1 (Nat.clog 2 (Nat.card (D.lifted.locals j)))) ≤ 2*(w j+1) := by
  have hh := Nat.clog_le_of_le_pow (D.size j)
  apply height_of_lt (by omega)
  apply lt_of_le_of_lt (max_le (show 1 ≤ (w j+1)^2 from Nat.pow_pos (Nat.succ_pos _))
    (hh.trans (Nat.pow_le_pow_left (Nat.le_succ _) _)))
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)

theorem weight_le :
    omegaWeight (lightNode D h s η B R x y E z J q a hc l hl i b gs hg hi) ≤ 2 * (LinearLayout.mass A w + u) := by
  let f := fun x => w (A.color x) + 1
  have he : (∑ x : keptLight D B, f x.val) ≤ LinearLayout.mass A w + u := by
    refine (Finset.sum_finset_coe f (keptLight D B)).le.trans
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_)
    unfold f LinearLayout.mass
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ]
    exact Nat.add_le_add_left h.slots _
  apply le_trans _ (Nat.mul_le_mul_left 2 he)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun t _ => height_local D (A.color t.val))

theorem light_class :
    Gamma u (lightNode D h s η B R x y E z J q a hc l hl i b gs hg hi).initialGroup :=
  ((GammaHat.perm (X := ↥(keptLight D B))
    (light_good D h s η B R x y E z J q a hc l hl i hi b gs hg).degree).subgroup _).gamma

end Chart

end Mixed
end GI.LogSquared.Positions
end

