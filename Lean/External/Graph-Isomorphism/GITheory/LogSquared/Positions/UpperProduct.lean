module

public import GITheory.LogSquared.Positions.MoveLocal
public import GITheory.LogSquared.Positions.Supplement
public import GITheory.Abelian.Heavy.Radical
public import GITheory.Bound.Enumeration.LocalFactor

@[expose] public section

/-!
# Embedding the whole family of minimal normal subgroups
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Upper
open RadicalFree
variable {Q : Type} [Group Q] (P : ∀ M : minima Q, Power M)

def system : Movement.Blocks Q (simpleType P) (simpleType P) where
  put := component P
  faithful := component_injective P
  commute := fun i j h x y => components_commute P i j h x y
  read _ := MonoidHom.id _
  onto _ := surjective_id
  central _ := Movement.Family.center_id

theorem faithful [Fintype (minima Q)] : Injective (system P).product := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  funext i
  have h := (system P).kernel_central x hx i
  rw [Simple.center_bot] at h
  exact h

def weight (i : Index P) := Nat.clog 2 (Nat.card (simpleType P i))

variable {I G : Type} [Group G] [Fintype I] (A : Named G I)
    [∀ i, Finite (A.E i)] [Finite G] {q : G →* Q}
    (hq : Surjective q) {k : ℕ} (hg : A.Gap q k)
include hq hg

theorem bound [Fintype (minima Q)] (main : CFSG) :
    k * Fintype.card (Index P) ≤ Named.countRate * A.linearCost ∧
    k * (∑ i, weight P i) ≤ Named.orderRate * A.squareCost :=
  A.gap_subproduct main hq hg (system P).product (faithful P)

end Upper

end GI.LogSquared.Positions
end

