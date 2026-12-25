module

public import GIReduce.LogSquared.Positions.TreePassiveWalk

@[expose] public section

/-!
# Resolve only the two boundary cases externally and recurse on the remaining calls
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

variable (D : Setup v)

local notation "remainingWork" => Setup.front v D
local notation "gate" => Task marking passive z.t
local notation "terminalReply" => branchReply ctx lhsV rhsV (terminalGroup tuple)
local notation "lastReply" => reply marking passive ctx lhsV rhsV z.t
local notation "smaller" => Permitted (S := grp) (K := gate)
    (J := Work.Job remainingWork) Sigma.fst (Work.dim remainingWork)
    (D.U.e*D.U.n) v.P.u z.M
local notation "replies" => Blocks.Phases.Answer terminalReply
    (Blocks.Phases.Answer (Work.Reply remainingWork) lastReply)

inductive Event (p : ℕ) [Fact p.Prime] (Y : Type) (z : Limits)
  | enter (v : Instance p Y z)
  | terminal (v : Instance p Y z) (g : v.q.H)
  | residual (v : Instance p Y z) (j : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t)

def Event.atNode : Event p Y z → Instance p Y z
  | .enter x | .terminal x _ | .residual x _ => x

structure Boundary where
  leaf : ∀ g, terminalReply g
  gap : ∀ j, lastReply j

abbrev Setup.Continue :=
  ∀ j : (remainingWork).Job, (D.next v j).d ≤ v.d → (D.next v j).P.rank < v.P.rank →
    Journal (Event p Y z) (D.next v j).Output

def Setup.route (a : Boundary v) (go : D.Continue v) :
    ∀ j : D.Call v, Journal (Event p Y z) (D.Response v j)
  | ⟨.inl g,_⟩ => ⟨a.leaf g,[.terminal v g],0⟩
  | ⟨.inr (.inl j),h⟩ => go j (h.1.trans (D.U.size v).le) h.2
  | ⟨.inr (.inr j),_⟩ => ⟨a.gap j,[.residual v j],0⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

