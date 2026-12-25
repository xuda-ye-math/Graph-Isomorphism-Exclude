module

public import GIReduce.LogSquared.Positions.TreePassiveKernelInput

@[expose] public section

/-!
# A terminal request retains the original module and only the passive action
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

def Instance.terminalInput (g : grp) : Cyclic (ZMod p) E.image v.d (leafAt g) where
  H := kernelAt
  incl := v.passiveEmbedding E hv
  injective := v.embedding_injective E hv
  seeds := v.leafSeeds
  F := v.q.F
  V := v.q.V
  C := v.q.C
  task := onKernel ctx kernelAt
  x := lhsV
  y := (v.q.task.move g 1).symm rhsV
  size := v.q.size
  restore := id

theorem Instance.terminal_short (g : grp) :
    (v.terminalInput E hv g).seeds.entries.length ≤ (Fintype.card Y)^2 := by
  have hd := terminalDomain marking passive tuple coherent
  have ht := (v.terminalInput E hv g).seeds.short
  have h : 2^(v.terminalInput E hv g).seeds.entries.length ≤ 2^(Nat.card Y * Nat.card Y) :=
    ht.trans (card_le_degree_pow hd.ρ hd.faithful)
  rw [Nat.card_eq_fintype_card,← pow_two] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem Instance.terminal_solvable [Group.IsSolvable E.image] (g : grp) :
    Group.IsSolvable (v.terminalInput E hv g).H :=
  Group.isSolvable_of_isSolvable_injective (v.terminalInput E hv g).injective

theorem Instance.enumeration (ha : v.active ≤ z.M) :
    (leafTails tuple gens v.P.u).length ≤ 2^z.M ∧
      (kernelAt).index ≤ 2^z.M := by
  have hl : leafCap v.P.u ≤ 2^z.M := Nat.pow_le_pow_right (by decide) ha
  exact ⟨(leaf_output tuple v.domain gens genAll v.P.u v.P.size).2.1.trans hl,
    (leaf_index tuple v.P.u v.P.size).trans hl⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

