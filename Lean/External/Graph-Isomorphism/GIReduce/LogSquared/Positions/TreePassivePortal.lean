module

public import GIReduce.LogSquared.Positions.TreePassiveAgrees

@[expose] public section

/-!
# Pass explicit generators, field bases and a translated comparison to each endpoint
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

variable (E : Envelope Y) (hv : E.Allows v) (hp : 0 < v.d)

abbrev TerminalSolver (p : ℕ) [Fact p.Prime] (E : Envelope Y) :=
  ∀ {d : ℕ} {α : Type} (q : Cyclic (ZMod p) E.image d α),
    0 < d → d ≤ E.size → {e n m : ℕ} →
    Basis (Fin e) (ZMod p) q.F → Basis (Fin n) q.F q.V → Basis (Fin m) q.F q.C →
      Stack.Reply (mixedSet q.task.action q.C q.x q.y)

/-- A strict-gap solver receives the same active family and prime dimension.
The caller retains the transport maps back to the old representation. -/
abbrev GapSolver :=
  ∀ w : Instance p Y z, w.P = v.P → w.d = v.d → E.Allows w →
    Gap (named w.P.L w.q.incl) (perm w.q.incl).toPerm.ker z.t →
    Bases w → w.Certificate

def Setup.endpoints (routine : D.Routines v)
    (finish : v.active ≤ z.M → TerminalSolver p E)
    (changeGroup : z.M < v.active → GapSolver v E) : Endpoints v D where
  leaf ha g :=
    let q := v.terminalInput E hv g
    q.restore (finish ha q hp hv.1 D.U.field D.U.space D.U.coeff)
  gap ha j he :=
    let w := v.residualInput j (D.forTask v routine j he)
    let W : Bases w := ⟨D.U.e,D.U.m,D.U.n,D.U.field,D.U.coeff,D.U.space⟩
    let h : E.Allows w := ⟨hv.1,hv.2.1,(v.residual_image j).trans hv.2.2⟩
    w.q.restore (changeGroup ha w rfl rfl h (v.residual_gap j) W).result

end Passive

end Mixed
end GI.LogSquared.Positions
end

