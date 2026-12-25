module

public import GIReduce.LogSquared.Positions.TreePassiveReached

@[expose] public section

/-!
# Keep the actual residual subgroup and translate the target before the product change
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

variable (j : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t)
local notation "baseGroup" => listGroup j.c.generators
local notation "inc" => v.q.incl.comp (MonoidHom.comp (Subgroup.subtype baseGroup) j.sub.group.subtype)

def Instance.residualInput (s : Seeds j.sub.group) : Instance p Y z where
  P := v.P
  d := v.d
  Output := reply marking passive ctx lhsV rhsV z.t j
  q := {
    H := j.sub.group
    incl := inc
    injective := v.q.injective.comp
      ((baseGroup).subtype_injective.comp j.sub.group.subtype_injective)
    seeds := s
    F := v.q.F
    V := v.q.V
    C := v.q.C
    task := onKernel (onKernel ctx baseGroup) j.sub.group
    x := lhsV
    y := (v.q.task.move j.c.rep 1).symm rhsV
    size := v.q.size
    restore := fun r => ⟨r.answer,r.sound,r.short⟩ }

omit [Fintype Y] [DecidableEq Y] in
theorem Instance.residual_image :
    (perm inc).toPerm.range ≤ (passive).toPerm.range := by
  simp only [perm,RightAction.toPerm_ofPerm]
  rintro _ ⟨g,rfl⟩
  exact ⟨g.val.val,rfl⟩

omit [Fintype Y] [DecidableEq Y] in
theorem Instance.residual_gap :
    Gap (named v.P.L inc) (perm inc).toPerm.ker z.t := by
  intro H hp hN hn
  refine j.sub.gap H hp ?_ hn
  intro g hg
  change ((passive).comap (baseGroup).subtype).toPerm g.val = 1
  have he := MonoidHom.mem_ker.mp (hN hg)
  exact he

end Passive

end Mixed
end GI.LogSquared.Positions
end

