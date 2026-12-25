module

public import GIReduce.LogSquared.Positions.TreePassiveInstance

@[expose] public section

/-!
# Construct the prime action and equality tests on embedded group elements
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

open Batch Coupling Blocks.Phases GI.LogSquared.Coordinates
attribute [local instance] Blocks.Operators.tower Blocks.Operators.finiteOp
  Blocks.Operators.spaceFinite indexEq

variable (v : Instance p Y z)
local notation "marking" => named v.P.L v.q.incl
local notation "passive" => perm v.q.incl
local notation "tuple" => label v.q.incl
local notation "coherent" => labeled v.P.L v.q.incl v.q.injective
local notation "factored" => through v.P.L v.q.incl

abbrev Instance.eqGroup : DecidableEq v.q.H := v.q.injective.decidableEq

abbrev Instance.prime : Module (ZMod p) v.q.V :=
  Module.compHom v.q.V (algebraMap (ZMod p) v.q.F)

attribute [local instance] Instance.prime

omit [Fintype Y] [DecidableEq Y] in
theorem Instance.scalar : IsScalarTower (ZMod p) v.q.F v.q.V :=
  IsScalarTower.of_compHom _ _ _

omit [Fintype Y] [DecidableEq Y] in
theorem Instance.finiteSpace : Finite v.q.V := Module.finite_of_finite v.q.F

abbrev Bases.eqField (U : Bases v) : DecidableEq v.q.F :=
  U.field.equivFun.injective.decidableEq

abbrev Instance.vectors (i : v.P.I) : Fintype ((marking).V i) := v.P.vectors i
abbrev Instance.vecEq (i : v.P.I) : DecidableEq ((marking).V i) := v.P.vecEq i
abbrev Instance.forms (i : v.P.I) : Fintype ((marking).covectors i) := v.P.forms i
abbrev Instance.formEq (i : v.P.I) : DecidableEq ((marking).covectors i) := v.P.formEq i
omit [Fintype Y] [DecidableEq Y] in
theorem Instance.fields (i : v.P.I) : Finite ((marking).E i) := v.P.fields i

end Passive

end Mixed
end GI.LogSquared.Positions
end

