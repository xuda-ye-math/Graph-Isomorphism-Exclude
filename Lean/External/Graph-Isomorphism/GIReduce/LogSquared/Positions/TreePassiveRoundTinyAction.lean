module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLocalStep

@[expose] public section

/-!
# A large simple quotient rules out imprimitive summands in an irreducible image
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.FiniteAlgebra Module
variable {B T E V : Type} [Group B] [Group T] [IsSimpleGroup T] [Finite T]
    [Field E] [AddCommGroup V] [Module E V] {J : Subgroup (V ≃ₗ[E] V)}
    {r : ℕ}

theorem tiny_action [Group.IsPerfect B] (f : B →* T) [Group.IsSolvable f.ker]
    (ho : Surjective f) {X : Type} [Finite X] (g : B →* Equiv.Perm X)
    (hs : Nat.card X < Simple.minIndex T) (x : B) : g x = 1 := by
  have hn : ¬ g.ker ≤ f.ker := fun h => hs.not_ge (RankThrough.degree g f ho h)
  have hm : (⊤ : Subgroup B).map f ≤ g.ker.map f := by
    rw [Simple.map_ker_eq_top f ho g hn]
    exact le_top
  exact GI.Abelian.Heavy.perfect_le_of_image_le hm (mem_top x)

theorem wide_primitive [Group.IsPerfect J] [FiniteDimensional E V]
    (f : J →* T) [Group.IsSolvable f.ker] (ho : Surjective f)
    (hi : Linear.Irreducible J.subtype) (hs : finrank E V < Simple.minIndex T) :
    Linear.Primitive J := by
  refine ⟨hi,fun t ht => ⟨fun A => ?_⟩⟩
  let i : Fin t := ⟨0,by omega⟩
  let j : Fin t := ⟨1,by omega⟩
  have := A.nontrivial i
  have hm : Nat.card (Fin t) < Simple.minIndex T := by
    rw [Nat.card_fin]
    rw [RankBlocks.dimension A hi i] at hs
    exact (Nat.le_mul_of_pos_right _ finrank_pos).trans_lt hs
  obtain ⟨x,hx⟩ := A.transitive hi i j
  rw [tiny_action f ho A.perm hm x] at hx
  exact Nat.zero_ne_one (congrArg Fin.val hx)

end Passive

end Mixed
end GI.LogSquared.Positions
end

