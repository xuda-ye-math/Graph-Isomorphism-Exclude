module

public import GIReduce.LogSquared.Positions.LightCharge

@[expose] public section

/-!
# Discharging the projected light service on the exact branches of the scalar algorithm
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

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)

variable (solver : ProductSolver D M x r)
    [Finite F] [DecidableEq F] {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
    (field : Basis (Fin e) (ZMod c) F) (aux : GI.Auxiliary.Solver.{0,0} F)

def weightedService : LightSolver D M h s x y solver := by
  intro t _ B J q _ g he
  let η := (D.subgroup s).subtype
  let θ := namedMap D η
  let out := (atSite D M h s x y t B J q).run (solver B)
  have hs := answer_success D θ (D.context M) x y t.val B J q out g he
  exact weightedTickets D h s θ B (D.context M) x y (ones D (D.context M) x) t.val J q
    (pivotOf D θ (D.context M) x y t.val B J q g hs) (D.pulled M).disjoint
    (spanList D θ (D.context M) x y t.val B J q g hs)
    (span_top D θ (D.context M) x y t.val B J q g hs)
    b (initialList D h s)
    (initial_generated D η (D.presentation h s).actual (D.presentation h s).actual_top h.slots)
    field aux

def fromWeighted : (D.node M h s b x y).Result :=
  fromTwo D M h main s b x y solver (weightedService D M h s b x y solver field aux) field

end Chart

end Mixed
end GI.LogSquared.Positions
end

