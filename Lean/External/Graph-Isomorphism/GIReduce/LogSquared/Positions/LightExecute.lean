module

public import GIReduce.LogSquared.Positions.LightWeighted

@[expose] public section

/-!
# Running the weighted dialogue with a service on pure permutation spans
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

open GI.Position.Batches.Mixed.Vector GI.Primitive GI.Position.BudgetTest
variable (aux : GI.Auxiliary.Solver.{0,0} F)

def weightedRoot (hi : i ∈ queries D R x B l hl) :=
  let N := lightRoot D h s η B R x y E z J q a hc l hl i b gs hg hi
  let hd := (light_good D h s η B R x y E z J q a hc l hl i hi b gs hg).degree
  GI.Position.Batches.Mixed.Vector.initial N.val ⟨u⟩ h.lower (light_class D h s η B R x y E z J q a hc l hl i hi b gs hg)
    (hd.trans (Nat.le_self_pow (by decide : 10 ≠ 0) _))
    N.property (lightCap_pos u) (Nat.le_mul_of_pos_left _ (by decide))

def weightedLight (hi : i ∈ queries D R x B l hl) :=
  (weightedRoot D h s η B R x y E z J q a hc l hl i b gs hg hi).execute field aux
    (Operations.ofFieldBasis D.lifted.Point field)

def weightedTickets : Requests D η R x y E z B J q a hc l hl :=
  fun i hi => lightReturn D h s η B R x y E z J q a hc l hl i b gs hg hi
    (weightedLight D h s η B R x y E z J q a hc l hl i b gs hg field aux hi)

theorem weighted_counts :
    let root := weightedRoot D h s η B R x y E z J q a hc l hl i b gs hg hi
    let ops := Operations.ofFieldBasis.{0} D.lifted.Point field
    let k := 2*(LinearLayout.mass A w + u)+u
    root.executedVisits field aux ops ≤ 2^(State.factor*k) ∧
    root.executedRequests field aux ops ≤ 2^(State.totalFactor*k) := by
  let N := lightRoot D h s η B R x y E z J q a hc l hl i b gs hg hi
  have hd := (light_good D h s η B R x y E z J q a hc l hl i hi b gs hg).degree
  have hk : omegaWeight N.val + u ≤ 2*(LinearLayout.mass A w + u)+u :=
    Nat.add_le_add_right (weight_le D h s η B R x y E z J q a hc l hl i hi b gs hg) _
  have ht := GI.Position.Batches.Mixed.Vector.effective_transport N.val ⟨u⟩ h.lower (light_class D h s η B R x y E z J q a hc l hl i hi b gs hg)
    (hd.trans (Nat.le_self_pow (by decide : 10 ≠ 0) _))
    N.property (lightCap_pos u) (Nat.le_mul_of_pos_left _ (by decide)) field aux
  exact ⟨ht.2.2.1.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hk)),
    ht.2.2.2.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hk))⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

