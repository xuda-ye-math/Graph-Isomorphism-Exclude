module

public import GIReduce.LogSquared.Positions.PrefixSchedule

@[expose] public section

/-!
# Producing the independent answer from an alignment and its light comparisons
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


structure Active where
  pivot : Pivot D η R x y z B J q
  gens : List (eligible D R x B)
  top : listGroup gens = ⊤
  light : Ticket D R x B → Result (remainder D η B)
  pair : ∀ p : Pair (productPair D η R x B), p.Reply

abbrev Packet := Option (Active D η R x y z B J q)

def Accurate (hc : D.lifted.LocalCommutes R) : Packet D η R x y z B J q → Prop
  | none => aligners D η R x y z B J q = ∅
  | some t => ∀ i ∈ queries D R x B t.gens t.top, answers (t.light i) =
      compareAt D η R x y E z B J q t.pivot hc i.1 i.2

def compute : Packet D η R x y z B J q → Candidates D η R x y z B J q
  | none => none
  | some t => some (t.pivot,((prepare D η R x B t.gens t.top).run t.light).run t.pair)

include h in
theorem compute_valid (p₀ : Packet D η R x y z B J q)
    (ht : Accurate D η R x y E z B J q hc p₀) :
    Valid D η R x y E z B J q (compute D η R x y z B J q p₀) := by
  cases p₀ with
  | none => exact ht
  | some t =>
    exact prepare_valid D η R x y E z B J q t.pivot hc t.gens t.top h t.pair t.light ht

variable (t₀ : Active D η R x y z B J q)

include h in
theorem active_count (ht : Accurate D η R x y E z B J q hc (some t₀)) :
    let p₀ := prepare D η R x B t₀.gens t₀.top
    (p₀.requests t₀.light).length ≤ 2^(14*r^2) * rowCap u r ∧
      ((p₀.run t₀.light).requests t₀.pair).length ≤ workLimit u r := by
  dsimp only
  rw [prepare_requests]
  refine ⟨queries_count D R x B t₀.gens t₀.top h,?_⟩
  rw [prepare,Query.run_bind,Query.run]
  apply matching_count D η R x y E z B J q t₀.pivot hc t₀.gens t₀.top h _ t₀.pair
  intro i hi
  let _ := frameEq D
  rw [Prefix.materialize_run _ t₀.light hi]
  exact ht i hi

end Chart

end Mixed
end GI.LogSquared.Positions
end

