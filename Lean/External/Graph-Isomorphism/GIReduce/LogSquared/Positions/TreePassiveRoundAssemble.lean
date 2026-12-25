module

public import GIReduce.LogSquared.Positions.TreePassiveRoundTranslate

@[expose] public section

/-!
# Assemble a product switch with only the actual coset index multiplier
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

include one in
theorem translated_small (f : ∀ i, (L i).child.Output)
    (i : J) (hi : i ∈ (translated v U B rs hr π η he L plan).requests f) :
    (L i).child.d ≤ v.d := by
  rw [translated_trace] at hi
  split at hi
  · contradiction
  obtain ⟨g,_,ha⟩ := List.mem_flatMap.mp hi
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun j => (L j).child.d) ha)).trans
    (one f g)

def assembleChange (b : ℕ) (hb : rs.length ≤ 2^b) : Switch R v C where
  Job := J
  next := L
  plan := translated v U B rs hr π η he L plan
  bound := b
  total f := (translated_sum v U B rs hr π η he L plan one f).trans
    (Nat.mul_le_mul_right _ hb)
  small := translated_small v U B rs hr π η he L plan one

end Passive

end Mixed
end GI.LogSquared.Positions
end

