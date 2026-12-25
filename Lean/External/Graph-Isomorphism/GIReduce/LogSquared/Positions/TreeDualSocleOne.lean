module

public import GIReduce.LogSquared.Positions.TreeDualSocleHigh

@[expose] public section

/-!
# Use a faithful graded action as a single named position
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function Module
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) [Finite V] (hi : Injective σ)

def alone : Named G Unit where
  E _ := F
  V _ := V
  dim _ := Module.Finite.of_finite
  action _ := Movement.right σ

include hi in
theorem alone_detect (x : G) (h : ∀ v, ((alone σ).action ()).act x v = v) : x = 1 :=
  inv_eq_one.mp (hi ((show σ x⁻¹ = 1 from LinearEquiv.ext h).trans (map_one σ).symm))

include hi in
theorem alone_gap : Gap (alone σ) ⊤ 0 := by
  intro H _ _ hn
  by_contra! h
  have he : Movement.amount ((alone σ).action ()) H = 0 := by
    simpa [Named.movement] using h
  apply hn
  exact bot_unique (fun g hg => mem_bot.mpr
    (alone_detect σ hi g ((Movement.trivial_iff _ H).mp he g hg)))

abbrev idle (G : Type) [Group G] := (1 : G →* PUnit)

include hi in
theorem alone_labels : Labels (alone σ) (idle G) (fun _ => MonoidHom.id G) where
  detect _ _ he := he ()
  central _ x h := by
    rw [alone_detect σ hi x h,map_one]
    exact one_mem _

theorem idle_solvable : Group.IsSolvable (idle G).range :=
  Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

