module

public import GIReduce.LogSquared.Positions.TreeDualChartTicket
public import Isomorphism.LogSquared.SamePrime

@[expose] public section

/-!
# Transfer the measured heavy trace to a scalar reply

The work field counts one scalar request plus its heavy stack charges.
The remaining operations, including light recursion, need separate prices.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed
open GI.Position GI.Position.Batches
open GI.Service GI.Position.WreathAction
open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

open Passive Passive.DualAxis
variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open GI.FiniteAlgebra.Transport GI.LogSquared.Models
open scoped Stack
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
variable [Fintype ι] [Fact p.Prime]
    {F V : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] (M : LineModel A F V)
    {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F]

variable (main : CFSG) (c : CoverFacts) (f : PolarFacts)

variable [DecidableEq G] (s : List A.ambient) (x y : V)


variable {e : ℕ} (field : Basis (Fin e) (ZMod p) F)

scoped notation "scalarCoefficient" => stackRate extra (comparisonRate threshold highThreshold) * 259

private theorem ticket_positive (a b : ℕ) : 0 < stackRate a b * 259 := by
  unfold stackRate
  omega

theorem traceCoefficient_pos : 0 < scalarCoefficient :=
  ticket_positive _ _

variable {m N j K : ℕ} (he : e ≤ N) (hb : n ≤ m^j)
    (hw : LinearLayout.mass A w + r^2 + (u+2) ≤ 259*K)

include he hb hw in
def traceReply :
    Dispatch.Result (D.node M h s b x y).solutions 0
      (2^(scalarCoefficient*K) * (m+N+2)^scalarPower j) := by
  let z := samePrime D h M b main c f s x y field
  refine ⟨z.answer,z.sound,allStackCost D h M b main c f s x y + 1,?_⟩
  rw [Nat.add_zero,Nat.zero_add,Nat.mul_one]
  exact scalar_ticket (samePrime_joint D h M b main c f s x y field).2.2 he hb hw

end Chart
end GI.LogSquared.Positions.Mixed
end
