module

public import GIReduce.LogSquared.Positions.TreePassiveNarrow

@[expose] public section

/-!
# Check only the selected supplement and the terminal size guard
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

def Setup.Admissible (q : D.Call v) : Prop :=
  match q.val with
  | .inl _ => v.active ≤ z.M
  | .inr (.inl _) => True
  | .inr (.inr j) => z.M < v.active ∧ j.sub.group = D.selected v j.c

abbrev Setup.checkable : DecidablePred (D.Admissible v) := by
  rintro ⟨g | (k | j),h⟩
  · exact inferInstanceAs (Decidable (v.active ≤ z.M))
  · exact isTrue True.intro
  · let _ := D.eqSub j.c
    exact inferInstanceAs (Decidable (z.M < v.active ∧ j.sub.group = D.selected v j.c))

theorem Setup.admitted_calls (main : CFSG) (g : ∀ i, D.Response v i) :
    ∀ j ∈ (D.plan v main).requests g, D.Admissible v j := by
  intro j hj
  have he := D.when_issued v main g _ hj
  rcases j with ⟨x | (k | l),h⟩
  · exact he.1
  · exact True.intro
  · exact ⟨he,D.selected_call v main g l (List.mem_map_of_mem (f := Subtype.val) hj)⟩

structure Endpoints where
  leaf : v.active ≤ z.M → ∀ g, terminalReply g
  gap : z.M < v.active → ∀ j : gate, j.sub.group = D.selected v j.c → lastReply j

def Setup.handle (a : Endpoints v D) (go : D.Continue v) :
    ∀ i : Subtype (D.Admissible v), Journal (Event p Y z) (D.Response v i.val)
  | ⟨⟨.inl g,_⟩,h⟩ => ⟨a.leaf h g,[.terminal v g],0⟩
  | ⟨⟨.inr (.inl j),h⟩,_⟩ => go j (h.1.trans (D.U.size v).le) h.2
  | ⟨⟨.inr (.inr j),_⟩,h⟩ => ⟨a.gap h.1 j h.2,[.residual v j],0⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

