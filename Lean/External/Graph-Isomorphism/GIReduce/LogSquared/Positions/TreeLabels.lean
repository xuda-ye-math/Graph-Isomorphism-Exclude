module

public import GIReduce.LogSquared.Positions.TreeRoute
public import GITheory.LogSquared.Positions.DefectMatrix

@[expose] public section

/-!
# Corrected projection bounds on every subgroup of the original independent labels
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

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open Discrepancy
variable {S : Type} [Group S] (f : S →* HeavyProduct D) (hi : Function.Injective f)

def atLabel (i : Heavy A w u) : S →* component D i :=
  (Pi.evalMonoidHom (component D) i).comp f

omit [DecidableEq X] in
include hi in
theorem label_joint : Joint (atLabel D f) (1 : S →* Unit) :=
  fun _ _ he _ => hi (funext he)

omit [DecidableEq X] in
theorem label_size (i : Heavy A w u) : Nat.card (component D i) ≤ 2^activeBits D i := by
  let E := (D.chart (A.color i.val)).elements
  let _ := Fintype.ofList E.rows E.all
  rw [activeBits,(D.chart (A.color i.val)).elements.length]
  exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

theorem label_periods (i : Heavy A w u) :
    Periods (component D i) (2^(productNamed D).width i) := by
  have hp := faithful_periods (D.chart (A.color i.val)).matrix (D.chart (A.color i.val)).faithful
  rw [(D.chart (A.color i.val)).weight] at hp
  rw [product_width]
  exact hp

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (ρ : ProjectiveRight F S V) (B : Finset (Heavy A w u))

abbrev correctedKernel := batchKernel ρ B (label_joint D f hi)

theorem label_bounds :
    Nat.card (S ⧸ correctedKernel D f hi ρ B) ≤ 2^(2 * ∑ i ∈ B, activeBits D i) ∧
    Periods (S ⧸ correctedKernel D f hi ρ B) (2^(2 * ∑ i ∈ B, (productNamed D).width i)) := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  let _ : ∀ i, Finite (component D i) := fun i =>
    let E := (D.chart (A.color i.val)).elements
    (Fintype.ofList E.rows E.all).finite
  exact Discrepancy.bounds ρ B (label_joint D f hi) _ _
    (fun i _ => label_size D i) (fun i _ => label_periods D i)

end Chart

end Mixed
end GI.LogSquared.Positions
end

