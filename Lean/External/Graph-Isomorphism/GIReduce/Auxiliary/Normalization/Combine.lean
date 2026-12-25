module

public import GIReduce.Auxiliary.Normalization.Step

@[expose] public section

/-!
# Combining solutions of the actual restricted subproblems

The returned representatives are already in the initial group.
Only successful children contribute generators. A final sift is
needed even when the cosets being combined are disjoint.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

open GI.FiniteAlgebra.Transport GI.Position.BudgetTest

structure Output (A : Set G) where
  answer : Option (GeneratorCoset G)
  exact : answers answer = A
  short : Short answer

namespace Output

variable (D : Data π) {T : Set G} {A : Set G} (ht : TernaryClosed A)
    (xs : List (Path π s)) (v : ∀ x : {x // x ∈ xs}, Output (x.val.target T))

def combine (h : (⋃ x ∈ xs, x.target T) = A) : Output A := by
  let : Finite G := D.finite
  let l := xs.attach.map fun x => (v x).answer
  have he : (⋃ a ∈ l, (GeneratorCoset.interpret a).solutions) =
      ⋃ x ∈ xs, x.target T := by
    ext g
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨a,ha,hg⟩
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨x.val,x.property,(v x).exact ▸ (show g ∈ answers (v x).answer from hg)⟩
    · rintro ⟨x,hx,hg⟩
      let i : {x // x ∈ xs} := ⟨x,hx⟩
      exact ⟨(v i).answer,List.mem_map_of_mem (List.mem_attach _ _),
        (show g ∈ answers (v i).answer from (v i).exact.symm ▸ hg)⟩
  rw [h] at he
  refine ⟨shorten D.test (GeneratorCoset.merge l),?_,shorten_limit D.test D.correct _⟩
  rw [shorten_exact _ D.correct]
  exact (GeneratorCoset.merge_correct l (he.symm ▸ ht)).trans he

end Output

end GI.Auxiliary.Normalization
