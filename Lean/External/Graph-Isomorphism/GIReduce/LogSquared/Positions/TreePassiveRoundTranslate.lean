module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCosets

@[expose] public section

/-!
# Compose the full coset sweep with the kernel comparisons on the common cover
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}
variable {R : Encoding p} [Fintype Y] [DecidableEq Y]
open GI.Service GI.LogSquared.Coordinates
variable (v : Instance p Y z) (U : Bases v) (B : Subgroup v.q.H)
    (rs : List v.q.H) (hr : Covers B rs)
    {Q X : Type} [Group Q] [Group X] (π : B →* Q) (η : X →* Q) (he : Function.Surjective η)
attribute [local instance] Instance.eqGroup
local notation "ctx" => v.q.task
local notation "lhsV" => v.q.x
local notation "rhsV" => v.q.y
local notation "replyAt" => branchReply ctx lhsV rhsV B

variable {J : Type} (L : J → Landing R v C)
variable (plan : ∀ g : v.q.H, Query (fun i => (L i).child.Output) (bridgeReply v B π η g))
    (one : ∀ f g, (((plan g).requests f).map (fun i => (L i).child.d)).sum ≤ v.d)

def projectPlan (g : v.q.H) : Query (fun i => (L i).child.Output) (replyAt g) :=
  (plan g).bind fun a => .done (projectBranch v B π η he g a)

def translated : Query (fun i => (L i).child.Output) v.Certificate :=
  (outerSweep v U B rs hr).substitute (projectPlan v B π η he L plan)

variable (f : ∀ i, (L i).child.Output)

theorem translated_trace :
    letI := U.eqField v
    (translated v U B rs hr π η he L plan).requests f =
      if zeroTest U.space lhsV || zeroTest U.space rhsV then []
      else rs.flatMap fun g => (plan g).requests f := by
  rw [translated,Query.requests_substitute,outer_trace]
  split
  · rfl
  simp only [projectPlan,Query.requests_bind,Query.requests,List.append_nil]

include one in
theorem translated_sum :
    (((translated v U B rs hr π η he L plan).requests f).map (fun i => (L i).child.d)).sum ≤ rs.length * v.d := by
  rw [translated_trace]
  split
  · exact Nat.zero_le _
  suffices ∀ l : List v.q.H,
      ((l.flatMap fun g => (plan g).requests f).map (fun i => (L i).child.d)).sum ≤ l.length * v.d from this rs
  intro l
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,
      Nat.succ_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add (one f g) ih

end Passive

end Mixed
end GI.LogSquared.Positions
end

