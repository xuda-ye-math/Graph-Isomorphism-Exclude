module

public import GIReduce.LogSquared.Positions.TreeCutPacket

@[expose] public section

/-!
# Recover subgroup elements by sifting and conjugate the projective action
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

theorem sift_value (g : j.range) :
    j (Passive.siftSection (faithfulDomain j hj D) D j s g) = g.val :=
  congrArg Subtype.val (Passive.siftSection_right (faithfulDomain j hj D) D j s g)

def back : j.range →* G where
  toFun := Passive.siftSection (faithfulDomain j hj D) D j s
  map_one' := Passive.siftSection_one _ _ _ _
  map_mul' g h := hj (by rw [map_mul,sift_value,sift_value,sift_value]; rfl)

theorem back_val (g : j.range) : j (back D j hj s g) = g.val := sift_value D j hj s g

theorem back_left (g : G) : back D j hj s (j.rangeRestrict g) = g :=
  hj (back_val D j hj s _)

def rebase : ProjectiveRight F j.range (Fin n → F) where
  act g := b.equivFun.symm.trans ((U.act (back D j hj s g)).trans b.equivFun)
  act_mul g h := by
    obtain ⟨c,hc⟩ := U.unit (back D j hj s g) (back D j hj s h)
    refine ⟨c,fun v => ?_⟩
    simp only [LinearEquiv.trans_apply, map_mul, hc, map_smul,
      LinearEquiv.symm_apply_apply]

variable (hs : ∀ g ∈ (f.comp j).ker, ∃ c : Fˣ, ∀ x, U.act g x = (c : F) • x)

include hs in
theorem rebase_scalar : ∀ g ∈ (f.comp j.range.subtype).ker, ∃ c : Fˣ,
    ∀ x, (rebase D j hj s U b).act g x = (c : F) • x := by
  intro g hg
  have he : back D j hj s g ∈ (f.comp j).ker := by
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,back_val]
    exact hg
  obtain ⟨c,hc⟩ := hs _ he
  refine ⟨c,fun v => ?_⟩
  simp only [rebase,LinearEquiv.trans_apply,hc,map_smul,LinearEquiv.apply_symm_apply]

theorem rebase_map (g : G) :
    ((rebase D j hj s U b).act (j.rangeRestrict g)).toLinearMap.comp b.equivFun.toLinearMap =
      b.equivFun.toLinearMap.comp (U.act g).toLinearMap := by
  apply LinearMap.ext
  intro v
  simp only [rebase,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,back_left]

end Cut

end Mixed
end GI.LogSquared.Positions
end

