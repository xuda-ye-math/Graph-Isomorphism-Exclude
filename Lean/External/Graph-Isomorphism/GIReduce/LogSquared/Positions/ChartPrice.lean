module

public import GIReduce.LogSquared.Positions.ChartRestrict
public import GITheory.LogSquared.Positions.LockedIndex

@[expose] public section

/-!
# Index of each locked test row on a supported subgroup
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
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable (B : Finset (Light A w u)) (hm : ∀ g, η g ∈ batch D B)
include hm

theorem light_bound (hu : Fintype.card X ≤ u) :
    Nat.card (light D η).range ≤ 2^(B.card * ((level u)^2+level u)) := by
  have hf (x : B) : Finite (D.lifted.locals (A.color x.val.val)) := by
    let _ := D.finite (A.color x.val.val)
    exact Finite.of_equiv _ (D.encode _).toEquiv
  have hl : Nat.card (Light A w u) ≤ 2^level u := by
    rw [Nat.card_eq_fintype_card]
    simpa using (inputs (w := 0) (card_light (A := A) (w := w) hu) (Nat.zero_le _)).1
  refine (Nat.card_le_card_of_injective _ (record_inj D η B hm)).trans ?_
  unfold Record
  rw [Nat.card_pi]
  have he (x : B) :
      Nat.card (D.lifted.locals (A.color x.val.val) × Light A w u) ≤ 2^((level u)^2+level u) := by
    rw [Nat.card_prod,pow_add]
    exact Nat.mul_le_mul ((D.size _).trans
      (inputs (Nat.zero_le u) x.val.property.le).2.2) hl
  refine (Finset.prod_le_prod (s := Finset.univ) (fun x _ => he x)).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe,← pow_mul,mul_comm]

theorem index {r : ℕ} (h : LinearLayout A w u r p) (hc : B.card ≤ limit r (level u))
    (x : (heavy D η fixedNames).Frame) (hx : (heavy D η fixedNames).length x ≤ 4*r)
    (i : Option (Heavy A w u)) :
    (testRow (heavy D η fixedNames) (light D η) x i).index ≤
      2^(5*r^2 + extra*(r^2+(u+2))) := by
  rw [pow_add]
  exact (test_index _ _ (width D η fixedNames h) x hx i).trans (Nat.mul_le_mul_left _
    ((light_bound D η B hm h.slots).trans (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_right _ hc).trans (rounded r u)))))

end Chart

end Mixed
end GI.LogSquared.Positions
end

