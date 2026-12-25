module

public import GIReduce.LogSquared.Positions.TreeCutFree

@[expose] public section

/-!
# The surviving column maps form a genuine affine action
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]

structure Strip (F G V W : Type) [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] where
  left : ProjectiveRight F G V
  right : G → W ≃ₗ[F] W
  offset : G → (W →ₗ[F] V)

variable (A : Strip F G V W)

def trailing (g : G) : End F (W →ₗ[F] V) where
  toFun b := (A.left.act g).toLinearMap.comp (b.comp (A.right g).toLinearMap)
  map_add' b c := LinearMap.ext fun w => map_add (A.left.act g) (b (A.right g w)) (c (A.right g w))
  map_smul' a b := LinearMap.ext fun w => map_smul (A.left.act g) a (b (A.right g w))

def runStrip (b : W →ₗ[F] V) (g : G) := trailing A g b + A.offset g

structure Coherent (A : Strip F G V W) : Prop where
  one : ∀ b, runStrip A b 1 = b
  mul : ∀ b g h, runStrip A b (g*h) = runStrip A (runStrip A b g) h

variable (ha : Coherent A)

theorem run_zero (g : G) : runStrip A 0 g = A.offset g := by
  rw [runStrip,map_zero,zero_add]

include ha in
theorem offset_mul (g h : G) :
    A.offset (g*h) = trailing A h (A.offset g) + A.offset h := by
  rw [← run_zero,ha.mul,run_zero]
  rfl

def stripLinear : LinearRight F G (W →ₗ[F] V) where
  act := trailing A
  act_one b := by
    have ho : A.offset 1 = 0 := (run_zero A 1).symm.trans (ha.one 0)
    simpa only [runStrip,ho,add_zero] using ha.one b
  act_mul g h b := by
    have he := ha.mul b g h
    simp only [runStrip,offset_mul A ha,map_add,add_assoc] at he
    exact add_right_cancel he

def stripAction : RightAction G (W →ₗ[F] V) :=
  (stripLinear A ha).affine A.offset (offset_mul A ha)

end Cut

end Mixed
end GI.LogSquared.Positions
end

