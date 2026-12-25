module

public import GIReduce.LogSquared.Positions.TreeCutStripRegular

@[expose] public section

/-!
# When the first offset can move, each label acts by a single affine transformation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
variable (A : Strip F G V W) (u : G → (R →ₗ[F] V))
variable (ho : OrbitLaws A u)
variable (hn : ¬ ∀ g, u g = 0) (m n : Arrays F R W V)

include ho hn in
theorem single_hit (g : G) : rowHit A u m n g ↔ rowMove A u m g = n := by
  refine ⟨?_,fun h => h ▸ row_hit A u m g⟩
  rintro ⟨a,d,rfl⟩
  obtain ⟨h,hh⟩ := not_forall.mp hn
  exact (pure_trivial A u ho h hh _ a d).symm

def singleAction : RightAction G (Arrays F R W V) where
  act := rowMove A u
  act_one b := (single_hit A u ho hn b b 1).mp (ho.one b)
  act_mul b g h := (single_hit A u ho hn b _ _).mp
    (ho.mul (row_hit A u b g) (row_hit A u _ h))

def bothParts (g : G) : End F (Arrays F R W V) :=
  ((A.left.act g).congrRight.toLinearMap).prodMap (trailing A g)

theorem both_sub (g : G) :
    bothParts A (R := R) g (m-n) = rowMove A u m g - rowMove A u n g := by
  rw [map_sub]
  apply Prod.ext
  · change leading A m.1 g - leading A n.1 g = (leading A m.1 g + u g) - (leading A n.1 g + u g)
    rw [add_sub_add_right_eq_sub]
  · change trailing A g m.2 - trailing A g n.2 = runStrip A m.2 g - runStrip A n.2 g
    rw [runStrip,runStrip,add_sub_add_right_eq_sub]

def bothLinear : LinearRight F G (Arrays F R W V) where
  act := bothParts A
  act_one x := by
    let T := singleAction A u ho hn
    calc
      _ = bothParts A 1 (x-0) := by rw [sub_zero]
      _ = T.act x 1 - T.act 0 1 := both_sub A u x 0 1
      _ = x := by rw [T.act_one,T.act_one,sub_zero]
  act_mul g h x := by
    let T := singleAction A u ho hn
    have he (b : Arrays F R W V) (i : G) :
        bothParts A i b = T.act b i - T.act 0 i := by
      exact (congrArg (bothParts A i) (sub_zero b)).symm.trans (both_sub A u b 0 i)
    rw [he x (g*h),he x g,T.act_mul,T.act_mul]
    exact (both_sub A u _ _ _).symm

end Cut

end Mixed
end GI.LogSquared.Positions
end

