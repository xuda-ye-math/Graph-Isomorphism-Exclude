module

public import GIReduce.LogSquared.Positions.TreeCutStripTranslate

@[expose] public section

/-!
# Combine multiple endpoint fields without summing charges for unused requests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections
variable {I G : Type} [Group G] {Q : I → Type}
    (R : ∀ i, Q i → Type) (fee : ∀ i, Q i → ℕ)

def familyReply (q : Σ i, Q i) := R q.1 q.2

def familyFee (q : Σ i, Q i) := fee q.1 q.2

variable (i : I) {α : Type}

def intoFamily : Query (R i) α → Query (familyReply R) α
  | .done a => .done a
  | .charge n q => .charge n (intoFamily q)
  | .ask k h => .ask ⟨i,k⟩ (fun a => intoFamily (h a))

theorem family_trace (r : ∀ q, familyReply R q) (x : Query (R i) α) :
    ((intoFamily R i x).requests r).map (familyFee fee) =
      (x.requests (fun k => r ⟨i,k⟩)).map (fee i) := by
  induction x with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask k h ih =>
    exact congrArg (List.cons (fee i k)) (ih (r ⟨i,k⟩))

def familyPlan {Z : Set G} {n : ℕ} (p : Plan (R i) (fee i) Z n) :
    Plan (familyReply R) (familyFee fee) Z n where
  program := intoFamily R i p.program
  bound r := by
    rw [family_trace]
    exact p.bound _

abbrev LocalTest {T : Type} (V : T → Type) (cost : T → ℕ) (Z : Set G) (n : ℕ) :=
  ∀ (B : Subgroup G) (t : G), Plan V cost {g : B | g.val*t ∈ Z} n

variable (Z : I → Set G) (n : I → ℕ) (test : ∀ j, LocalTest (R j) (fee j) (Z j) (n j))
    (s : Passive.Seeds G)

def common (l : List I) := {g | ∀ j ∈ l, g ∈ Z j}

omit [Group G] in
theorem common_tail (l : List I) : common Z (i::l) ⊆ common Z l :=
  fun _ h j hj => h j (List.mem_cons_of_mem _ hj)

theorem common_local (l : List I) (c : GeneratorCoset G) (hc : c.solutions = common Z l) :
    {g : Tail.group c | g.val*c.rep ∈ Z i} =
      {g : Tail.group c | g.val*c.rep ∈ common Z (i::l)} := by
  ext g
  have he : g.val*c.rep ∈ common Z l := by
    rw [← hc,GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
    exact g.property
  exact ⟨fun h j hj => (List.mem_cons.mp hj).elim (fun eq => eq.symm ▸ h) (he j),
    fun h => h i List.mem_cons_self⟩

def compareAll [Finite G] (l : List I) :
    Plan (familyReply R) (familyFee fee) (common Z l) (l.map n).sum := by
  induction l with
  | nil =>
    have he : common Z [] = Set.univ := Set.eq_univ_of_forall fun _ _ h => (List.not_mem_nil h).elim
    rw [he]
    exact ⟨.done (allLabels s),fun _ => le_rfl⟩
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_comm]
    refine sequence (common_tail j Z l) ih ?_
    intro c hc
    exact finish (rename (familyPlan R fee j (test j (Tail.group c) c.rep))
      (common_local j Z l c hc)) (returnInside c ((common_tail j Z l).trans hc.ge))

end Cut

end Mixed
end GI.LogSquared.Positions
end

