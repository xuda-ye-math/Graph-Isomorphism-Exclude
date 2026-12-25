module

public import GIReduce.LogSquared.Positions.MarkInverse

@[expose] public section

/-!
# Pulling a single marked test along both independent factors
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

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)

open Coupling GI.FiniteAlgebra.Transport
variable (a : Pivot D η R x y z B J q)

abbrev togetherMap :=
  Coupling.product (eligible D R x B).subtype (remainingMap D η B) (factors_commute D η R x B)

variable (hc : D.lifted.LocalCommutes R)
    (b : eligible D R x B × remainder D η B)
    (m : (globalHeavy D).Frame) (i : Option (Heavy A w u))

include hc in
theorem mark_entry :
    passesMark D η R x y E z B J q a b.1 b.2 (m,i) ↔
      R.entry (coefficient D R x E B (m,i)) (destination D η R x y z B J q a)
        (spaceAt D R x B) x (togetherMap D η R x B b)⁻¹ := by
  have he : togetherMap D η R x B b = b.1.val*b.2.val.val :=
    (factors_commute D η R x B b.1 b.2).eq.symm
  rw [he]
  exact inverse_entry (E B.val) (source D R x B.val) _ rfl (commute D R hc B.val)
    (marked D R x B (m,i)) b.1 b.2.val

abbrev atBatch := localHeavy D R B.val (spaceAt D R x B)

theorem mark_pull {c : Cˣ}
    (he : (spaceAt D R x B).map (R.move (togetherMap D η R x B b) c).toLinearMap =
      spaceAt D R x B) (w : RowEnd F (spaceAt D R x B))
    (hw : w ∈ coefficient D R x E B (shifted (atBatch D R x B) b.1 m,i)) :
    pull he w ∈ coefficient D R x E B (m,i) := by
  refine (E B.val).pull_test (E B.val) (marked D R x B (m,i))
    (marked D R x B (shifted (atBatch D R x B) b.1 m,i)) he ?_ hw
  intro g hg
  have h := return_test (atBatch D R x B) (localLight D R B.val (spaceAt D R x B))
    b.1 g m i hg
  have heq : togetherMap D η R x B b*g.val*(togetherMap D η R x B b)⁻¹ =
      (b.1*g*b.1⁻¹).val := by
    change b.2.val.val * b.1.val * g.val * (b.2.val.val * b.1.val)⁻¹ = _
    rw [mul_inv_rev,← mul_assoc,mul_assoc b.2.val.val,mul_assoc b.2.val.val]
    change b.2.val.val * (b.1*g*b.1⁻¹).val * b.2.val.val⁻¹ = _
    rw [← (show Commute (b.1*g*b.1⁻¹).val b.2.val.val from
      factors_commute D η R x B (b.1*g*b.1⁻¹) b.2).eq, mul_inv_cancel_right]
  rw [heq]
  exact ⟨(b.1*g*b.1⁻¹).property.1,fun _ => h⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

