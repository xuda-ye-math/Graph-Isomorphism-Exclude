module

public import GIReduce.LogSquared.Positions.TreeCutRebase

@[expose] public section

/-!
# Preserve the complete solution set and exact dimension on the positive branch
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open scoped GI.LogSquared.Positions.Mixed.Stack
variable {F K L : Type} [Field F] [Group K] [Group L] {f : K →* L}
variable {G P V : Type} [Group G] [AddCommGroup V] [Module F V]
    [Fintype P] [DecidableEq P] [DecidableEq K]
    (D : Domain K P) (j : G →* K) (hj : Function.Injective j) (s : Passive.Seeds G)
    (U : Blocks.Sections.Cover F F G V) {n r : ℕ} (b : Basis (Fin n) F V)
variable (hs : ∀ g ∈ (f.comp j).ker, ∃ c : Fˣ, ∀ x, U.act g x = (c : F) • x)
    {X Y : Submodule F V} (bx : Basis (Fin r) F X) (byy : Basis (Fin r) F Y)
    (hr : 0 < r)

def encode : Packet F f where
  H := j.range
  seeds := Passive.rangeSeeds D j s
  n := n
  r := r
  pos := hr
  fit := Stack.rank_le bx b
  ρ := rebase D j hj s U b
  scalar := rebase_scalar D j hj s U b hs
  x := b.equivFun.toLinearMap.comp (Stack.frame bx)
  y := b.equivFun.toLinearMap.comp (Stack.frame byy)
  hx := b.equivFun.injective.comp (Stack.frame_injective bx)
  hy := b.equivFun.injective.comp (Stack.frame_injective byy)

local notation "q₀" => encode D j hj s U b hs bx byy hr

theorem encode_exact : j.rangeRestrict ⁻¹' hit q₀ = labels U X Y := by
  rw [hit_eq]
  ext g
  change (b.equivFun.toLinearMap.comp (Stack.frame bx)).range.map
      ((rebase D j hj s U b).act (j.rangeRestrict g)).toLinearMap =
    (b.equivFun.toLinearMap.comp (Stack.frame byy)).range ↔ X.map (U.act g).toLinearMap = Y
  rw [LinearMap.range_comp,LinearMap.range_comp,Stack.frame_range,Stack.frame_range,
    ← Submodule.map_comp,rebase_map,Submodule.map_comp]
  exact (Submodule.map_injective_of_injective (f := b.equivFun.toLinearMap)
    b.equivFun.injective).eq_iff

def decode (a : Stack.Reply (hit q₀)) : Stack.Reply (labels U X Y) := by
  letI := hj.decidableEq
  rw [← encode_exact D j hj s U b hs bx byy hr]
  exact Passive.sectionAnswer (faithfulDomain j hj D) D j s a

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem encode_price : packetSize q₀ p = charge (finrank (ZMod p) F) X := by
  rw [charge,finrank_eq_card_basis bx,finrank_eq_card_basis b,Fintype.card_fin,Fintype.card_fin]
  rfl

end Cut

end Mixed
end GI.LogSquared.Positions
end

