module

public import GIReduce.LogSquared.Positions.TreePassiveCount

@[expose] public section

/-!
# Construct terminal generators and embed the kernel into the original passive image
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

attribute [local instance] Instance.eqGroup Instance.prime Instance.scalar
  Instance.finiteSpace Instance.vectors Instance.vecEq Instance.forms Instance.formEq Instance.fields
local notation "grp" => v.q.H
local notation "ctx" => v.q.task
local notation "lhsV" => v.q.x
local notation "rhsV" => v.q.y
local notation "gens" => v.q.seeds.entries
local notation "genAll" => v.q.seeds.top
local notation "origin" => source marking (RightAction.toPerm passive) tuple coherent

local notation "kernelAt" => terminalGroup tuple
local notation "leafAt" => branchReply ctx lhsV rhsV kernelAt
variable (E : Envelope Y) (hv : E.Allows v)

def Instance.leafSeeds : Seeds kernelAt where
  entries := leafList tuple v.domain gens genAll v.P.u v.P.size
  top := (leafList_spec tuple v.domain gens genAll v.P.u v.P.size).1
  short := by
    let _ := Finite.of_injective _ v.domain.faithful
    rw [leafList,fullList,liftList_length]
    have h := compressWith_order v.domain.member_iff
      (smallGenerators _ _ (terminalTest_iff tuple) gens (leafCap v.P.u))
    have he := (leaf_output tuple v.domain gens genAll v.P.u v.P.size).1.generated
    rw [← he]
    exact h

def Instance.passiveEmbedding : kernelAt →* E.image :=
  ((passive).toPerm.comp (kernelAt).subtype).codRestrict E.image
    (fun g => hv.2.2 ⟨g.val,rfl⟩)

omit [DecidableEq Y] in
theorem Instance.embedding_injective : Function.Injective (v.passiveEmbedding E hv) := by
  intro x y he
  apply Subtype.ext
  refine joint marking (passive).toPerm tuple coherent x.val y.val ?_
    (congrArg Subtype.val he)
  exact fun i => congrFun ((MonoidHom.mem_ker.mp x.property).trans
    (MonoidHom.mem_ker.mp y.property).symm) i

omit [DecidableEq Y] in
theorem Instance.kernel_small {b : ℕ} (h : Small b E.image) (h' : E.Allows v) :
    Small b kernelAt :=
  fun T _ _ _ ht => h T (ht.along_injective _ (v.embedding_injective E h'))

end Passive

end Mixed
end GI.LogSquared.Positions
end

