module

public import GIReduce.LogSquared.Positions.ChartMatch

@[expose] public section

/-!
# Solvable selection on the original positions

The descent enumerates subsets of positions. Keep the local regular
points in the faithful action, without using them as new positions.
The quotient argument only needs the universal property of the descent.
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

attribute [local instance] vectorEq heavyVectors formEq forms pointType
variable [Fintype ι] [DecidableEq S] (hi : Function.Injective η)
    (l : List S) {r : ℕ}

abbrev positioned :=
  (D.lifted.domain D.positionOrder.positions (fun x => D.atColor (A.color x))
    D.positionOrder.complete (fun _ => D.color_full _)).restrict η hi

omit [Fintype ι] [DecidableEq S] in
include hi in
theorem placed_injective : Function.Injective (D.lifted.action.comp η) :=
  D.lifted.ambient.subtype_injective.comp hi

omit [DecidableEq S] in
theorem placed_size (h : LinearLayout A w u r p) (x : X) :
    Nat.card (localMap (D.lifted.action.comp η) x).range ≤ 2^(r^2) := by
  have sub : (localMap (D.lifted.action.comp η) x).range ≤ D.lifted.locals (A.color x) := by
    rintro _ ⟨g,rfl⟩
    exact D.lifted.local_mem (η g.val) x
  exact (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective sub)).trans (D.occupancy h x)

def chooseSolvable (hl : listGroup l = ⊤) (h : LinearLayout A w u r p) (main : CFSG) :
    Batches.Selection (core D η fixedNames r)
    (2^(rate*(LinearLayout.mass A w+u))) (Nat.card D.lifted.Point ^ 2) := by
  have : Finite S := Finite.of_injective _ hi
  let R := positioned D η hi
  have inj := placed_injective D η hi
  have bound := placed_size D η h
  have hs := R.solution_spec inj D.positionOrder.positions D.positionOrder.complete bound
    (MonoidHom.id S) l hl
  refine ⟨R.solution inj D.positionOrder.positions D.positionOrder.complete bound l,
    hs.1, by simpa only [pow_two] using hs.2.1, ?_⟩
  let K := join (heavy D η fixedNames) (light D η) r (level u)
  obtain ⟨c⟩ := CompositionChain.exists_for (S ⧸ K)
  have hr : 1 < r := (by decide : 1 < 3).trans_le h.width
  have hu : 0 < level u := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega))
  have hg := quotient (heavy D η fixedNames) (modules D η) (light D η)
    main hr hu (width D η fixedNames h) (control D η h.slots)
    (QuotientGroup.mk'_surjective K) (by rw [QuotientGroup.ker_mk']) c
  exact (R.all_quotients inj D.positionOrder.positions D.positionOrder.complete bound l hl K c).trans
    (hg.trans (Nat.pow_le_pow_right (by decide) (cost D η fixedNames h.slots)))

end Chart

end Mixed
end GI.LogSquared.Positions
end
