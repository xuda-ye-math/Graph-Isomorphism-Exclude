module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFibrePlan

@[expose] public section

/-!
# A single request suffices when the retained comparison already has scalar kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable [Fintype Y] (main : CFSG) (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)
variable (hs : Small b v.q.H)
open FrameTree

local notation "newBudget" => nextLimits z k b (pairMass P ι D)
local notation "matrixData" => nextPanel v q hq P ι hi D h main gap hs

open GI.Service GI.LogSquared.Classical.Natural
variable [DecidableEq Y] {Z X N W : Type} [Fintype Z] [DecidableEq Z]
    [Group N] [DecidableEq N] [Group.IsSolvable N] [Group W]
    [Fintype X] [DecidableEq X]
    (B : Subgroup v.q.H) (π : B →* W) (η : Paired.product D N →* W)
attribute [local instance] Instance.eqGroup

variable (U : Bases v) (s : Seeds (bridge π η))
local notation "restricted" => onKernel (Cyclic.task (Instance.q v)) B

def translatedJob (g : v.q.H) : Cyclic (ZMod p) (bridge π η) v.d (bridgeReply v B π η g) where
  H := bridge π η
  incl := MonoidHom.id _
  injective := injective_id
  seeds := s
  F := v.q.F
  V := v.q.V
  C := v.q.C
  task := bridgeTask v B π η
  x := v.q.x
  y := (v.q.task.move g 1).symm v.q.y
  size := v.q.size
  restore := id

def directPlan (hc : scalarFibre restricted π) : FibrePlan v P ι D B π η where
  Job := v.q.H
  dim _ := v.d
  value := bridgeReply v B π η
  task := translatedJob v P ι D B π η s
  bases _ := ⟨U.e,U.m,U.n,U.field,U.coeff,U.space⟩
  scalar _ := by
    intro x hx
    have he : forward π η x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    exact hc (back π η x) (MonoidHom.mem_ker.mpr
      ((bridge_agree π η x).trans ((congrArg η he).trans (map_one η))))
  plan g := Query.request g
  budget r g := by simp

attribute [local instance] Instance.finite_source

def simplePlan (hp : IsPGroup p π.ker)
    (hir : InnerIrreducible (onKernel v.q.task B).action (MonoidHom.id B)) :
    FibrePlan v P ι D B π η :=
  let _ := charP_of_injective_algebraMap (algebraMap (ZMod p) v.q.F).injective p
  directPlan v P ι D B π η U s (primary_scalar (onKernel v.q.task B) π hp hir)

end Passive

end Mixed
end GI.LogSquared.Positions
end

