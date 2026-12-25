module

public import GIReduce.Position.Equalizer.Correct

@[expose] public section

/-!
# Intersect two cosets in a group with a faithful position presentation

The only group operations used by the solver are evaluation, orbit
search, Schreier generators and membership tests. In particular there
is no recursive call to a general intersection or isomorphism solver.
-/

namespace GI.Position.Equalizer

open Batches Batches.Coupling GI.FiniteAlgebra.Transport BudgetTest

universe u v
variable {G X : Type v} {S : Type u} {P : Type*}
  [Group G] [Group S] [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
  [DecidableEq S] {w : S →* Wreath G X} (R : Domain w P) (d : Tables.Subset.Domain X)

omit [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [DecidableEq S] in
theorem pair_injective : Function.Injective (Paired.action R.action R.action).toPerm := by
  intro g h e
  have he (x) := congrArg (fun p : Equiv.Perm (P ⊕ P) => p⁻¹ x) e
  simp only [RightAction.inv_toPerm_apply] at he
  apply Prod.ext
  · exact R.action.eq_of_act_eq R.injective (fun x => Sum.inl.inj (he (.inl x)))
  · exact R.action.eq_of_act_eq R.injective (fun x => Sum.inr.inj (he (.inr x)))

def member := Sift.fastMember (Paired.action R.action R.action)
  (R.points.map Sum.inl ++ R.points.map Sum.inr)

omit [Fintype X] [DecidableEq X] in
theorem member_spec : MembershipSpec (member R) := by
  apply Sift.fastMember_correct _ (pair_injective R)
  rintro (x|x)
  · exact List.mem_append_left _ (List.mem_map_of_mem (R.complete x))
  · exact List.mem_append_right _ (List.mem_map_of_mem (R.complete x))

variable (q : Pair S)

def input : GeneratorCoset (S × S) :=
  ⟨productGenerators q.left.generators q.right.generators,(q.left.rep,q.right.rep)⟩

omit [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [DecidableEq S] in
theorem input_iff (x : S × S) :
    x ∈ (input q).solutions ↔ x.1 ∈ q.left.solutions ∧ x.2 ∈ q.right.solutions := by
  rw [input,GeneratorCoset.solutions,mem_rightSet]
  simp only [listGroup_product]
  rfl

def run := compute R d (member R) (Fintype.card X) Finset.univ (input q)

theorem visits : (run R d q).visits ≤ 2^(6*Fintype.card X) := by
  have h := (compute_spec R d (member R) (member_spec R) (Fintype.card X)
    Finset.univ (Finset.card_univ.le)).2 (input q) (root_ready w _)
  rwa [Finset.card_univ] at h

theorem run_exact (hw : Function.Injective w) :
    answers (run R d q).answer = {x | x.1 ∈ q.left.solutions ∧ x.2 ∈ q.right.solutions ∧ x.1 = x.2} := by
  have h := (compute_spec R d (member R) (member_spec R) (Fintype.card X)
    Finset.univ Finset.card_univ.le).1 (input q) (root_ready w _)
  refine h.trans ?_
  ext x
  simp only [constrained,Set.mem_ofPred_eq,input_iff,all_agree hw,and_assoc]

def intersect := shorten (Sift.fastMember R.action R.points)
  ((run R d q).answer.map (GeneratorCoset.project (MonoidHom.fst S S)))

theorem intersect_exact (hw : Function.Injective w) : answers (intersect R d q) = q.solutions := by
  rw [intersect,shorten_exact _ (Sift.fastMember_correct _ R.injective _ R.complete)]
  have h (a : Option (GeneratorCoset (S × S))) :
      answers (a.map (GeneratorCoset.project (MonoidHom.fst S S))) = Prod.fst '' answers a := by
    cases a with
    | none => exact (Set.image_empty _).symm
    | some c => exact GeneratorCoset.project_correct _ _
  rw [h,run_exact R d q hw]
  ext x
  exact ⟨fun ⟨y,⟨hl,hr,he⟩,hx⟩ => hx ▸ (show y.1 ∈ q.solutions from ⟨hl,he.symm ▸ hr⟩),
    fun h => ⟨(x,x),⟨h.1,h.2,rfl⟩,rfl⟩⟩

def solve (hw : Function.Injective w) : q.Reply :=
  let := Finite.of_injective _ R.injective
  ⟨intersect R d q,intersect_exact R d q hw,
    shorten_limit _ (Sift.fastMember_correct _ R.injective _ R.complete) _⟩

end GI.Position.Equalizer
