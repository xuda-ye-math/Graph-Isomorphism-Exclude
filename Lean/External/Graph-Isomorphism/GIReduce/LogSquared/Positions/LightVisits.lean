module

public import GIReduce.LogSquared.Positions.LightRun

@[expose] public section

/-!
# Charging every reached light tree to the original layout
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

variable [Finite F] {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
    (field : Basis (Fin e) (ZMod c) F)

def treeExponent (W u : ℕ) := (14+LightTree.leafScale)*(W+u) + LightTree.leafScale*u

def ticketVisits (hi : i ∈ queries D R x B l hl) :=
  LightTree.totalVisits w u (Operations.ofFieldBasis D.lifted.Point field) field
    (lightRoot D h s η B R x y E z J q a hc l hl i b gs hg hi)

theorem ticket_bound :
    ticketVisits D h s η B R x y E z J q a hc l hl i b gs hg field hi ≤
      2^treeExponent (LinearLayout.mass A w) u := by
  have hm : LightTree.mass w u (lightNode D h s η B R x y E z J q a hc l hl i b gs hg hi) ≤ LinearLayout.mass A w + u := by
    let f := fun x => w (A.color x) + 1
    change (∑ x : keptLight D B, f x.val) ≤ _
    refine (Finset.sum_finset_coe f (keptLight D B)).le.trans
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans ?_)
    unfold f LinearLayout.mass
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ]
    exact Nat.add_le_add_left h.slots _
  refine (LightTree.total_bound w u _ field (lightRoot D h s η B R x y E z J q a hc l hl i b gs hg hi)
    (light_good D h s η B R x y E z J q a hc l hl i hi b gs hg)).trans ?_
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _)

def branchVisits :=
  ((queries D R x B l hl).attach.map fun j =>
    ticketVisits D h s η B R x y E z J q a hc l hl j.val b gs hg field j.property).sum

theorem branchVisits_le :
    branchVisits D h s η B R x y E z J q a hc l hl b gs hg field ≤
    (queries D R x B l hl).length * 2^treeExponent (LinearLayout.mass A w) u := by
  unfold branchVisits
  refine (List.sum_le_length_nsmul _ (2^treeExponent (LinearLayout.mass A w) u) ?_).trans ?_
  · intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact ticket_bound D h s η B R x y E z J q a hc l hl _ j.property b gs hg field
  · rw [List.length_map,List.length_attach,smul_eq_mul]

end Chart

end Mixed
end GI.LogSquared.Positions
end

