module

public import GIReduce.LogSquared.Positions.PrefixProduct
public import GIReduce.LogSquared.Positions.PrefixMaterial

@[expose] public section

/-!
# One saved answer per occurrence of a marked complement request
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
variable [Fintype ι] {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) {r : ℕ}
    (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤) (h : LinearLayout A w u r p)
    (t : (globalHeavy D).Frame × Option (Heavy A w u))

open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms pointType

variable (reply : ((globalHeavy D).Frame × Option (Heavy A w u)) →
    eligible D R x B → Option (GeneratorCoset (remainder D η B)))



variable (service : ∀ p : Pair (productPair D η R x B), p.Reply)

abbrev Ticket := ((globalHeavy D).Frame × Option (Heavy A w u)) × eligible D R x B

abbrev LightPlan := Query (fun _ : Ticket D R x B => Result (remainder D η B))

def prepare : LightPlan D η R x B
    (Plan (productPair D η R x B) (Result (productPair D η R x B))) :=
  let _ : DecidableEq (globalHeavy D).Frame := frameEq D
  (Prefix.materialize (K := remainder D η B) (queries D R x B l hl)).bind fun s =>
    .done (matching D η R x B l hl (fun m u => s (m,u)))

variable (light : Ticket D R x B → Result (remainder D η B))

theorem prepare_requests :
    (prepare D η R x B l hl).requests light = queries D R x B l hl := by
  let _ : DecidableEq (globalHeavy D).Frame := frameEq D
  rw [prepare,Query.requests_bind,Query.requests,Prefix.materialize_requests,List.append_nil]

include h in
theorem prepare_valid (hr : ∀ i ∈ queries D R x B l hl, answers (light i) =
      compareAt D η R x y E z B J q a hc i.1 i.2) :
    Valid D η R x y E z B J q
      (some (a,((prepare D η R x B l hl).run light).run service)) := by
  rw [prepare,Query.run_bind,Query.run]
  apply matching_valid D η R x y E z B J q a hc l hl h _ service
  intro i hi
  let _ := frameEq D
  rw [Prefix.materialize_run _ light hi]
  exact hr i hi

end Chart

end Mixed
end GI.LogSquared.Positions
end

