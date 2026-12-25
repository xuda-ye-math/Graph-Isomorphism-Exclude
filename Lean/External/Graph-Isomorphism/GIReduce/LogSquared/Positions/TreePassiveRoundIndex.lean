module

public import GIReduce.LogSquared.Positions.TreePassiveRoundAssemble

@[expose] public section

/-!
# Read the change exponent from the actual transversal without an index oracle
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

variable (test : v.q.H → Bool) (ok : ∀ g, test g ↔ g ∈ B)
    (limit : ℕ) (enough : B.index ≤ limit)
local notation "roots" => v.q.seeds.entries
local notation "reps" => tails B test ok roots limit

omit [DecidableEq Y] in
include enough in
theorem change_cover : Covers B reps ∧ (reps).length = B.index := by
  let _ := Finite.of_injective _ v.domain.faithful
  have ho := RightCosets.output B test ok roots limit v.q.seeds.top enough
  exact ⟨ho.covers,RightCosets.count B ho.distinct ho.covers⟩

def indexedChange : Switch R v C :=
  assembleChange v U B reps (change_cover v B test ok limit enough).1 π η he L plan one
    (Nat.clog 2 (reps).length) (Nat.le_pow_clog (by decide) _)

theorem change_exponent :
    (indexedChange v U B π η he L plan one test ok limit enough).bound =
      Nat.clog 2 B.index :=
  congrArg (Nat.clog 2) (change_cover v B test ok limit enough).2

theorem change_estimate (f : ∀ i, (L i).child.Output) :
    let s := indexedChange v U B π η he L plan one test ok limit enough
    ((s.plan.requests f).map s.dim).sum ≤ B.index * v.d := by
  intro s
  rw [← (change_cover v B test ok limit enough).2]
  exact translated_sum v U B reps (change_cover v B test ok limit enough).1
    π η he L plan one f

end Passive

end Mixed
end GI.LogSquared.Positions
end

