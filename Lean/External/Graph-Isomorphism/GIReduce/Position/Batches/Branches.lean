module

public import GIReduce.Position.Batches.Assembly
public import GIReduce.Query.Bounds

@[expose] public section

/-!
# Combining the verified branches for one entry

All branches use the same request service. Each branch first restricts
its independent candidates to the actual coset. The union is a single
table cell and is therefore ternary closed, even when it is empty.
-/

namespace GI.Position.Batches

open GI.FiniteAlgebra.Transport

variable {L Q : Type*} [Group L] {Reply : Q → Type*}
  (qs : List (GeneratorCoset L))
  (solve : GeneratorCoset L → Query Reply (Option (GeneratorCoset L)))
  (service : ∀ q, Reply q)

def assemble : Query Reply (Option (GeneratorCoset L)) :=
  ((Query.collect (Reply := fun _ : GeneratorCoset L => Option (GeneratorCoset L))
    (fun _ z => z) qs).substitute solve).bind fun rs =>
      .done (GeneratorCoset.merge (rs.map Prod.snd))

theorem assemble_run :
    (assemble qs solve).run service =
      GeneratorCoset.merge (qs.map fun q => (solve q).run service) := by
  rw [assemble,Query.run_bind,Query.run_substitute,Query.collect_run,Query.run,List.map_map]
  rfl

theorem assemble_requests :
    (assemble qs solve).requests service = qs.flatMap fun q => (solve q).requests service := by
  rw [assemble,Query.requests_bind,Query.requests_substitute,Query.collect_requests,
    Query.requests,List.append_nil]

theorem assemble_count (m : ℕ) (h : ∀ q ∈ qs, ((solve q).requests service).length ≤ m) :
    ((assemble qs solve).requests service).length ≤ qs.length*m := by
  rw [assemble_requests]
  exact Query.flatMap_length_le _ _ _ h

theorem assemble_correct (S : Set L) (ht : TernaryClosed S)
    (hc : ∀ l ∈ S, ∃ q ∈ qs, l ∈ q.solutions)
    (hs : ∀ q ∈ qs, answers ((solve q).run service) = q.solutions ∩ S) :
    answers ((assemble qs solve).run service) = S := by
  let rs := qs.map fun q => (solve q).run service
  have he : (⋃ a ∈ rs, answers a) = S := by
    ext g
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨a,ha,hg⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      rw [hs q hq] at hg
      exact hg.2
    · intro hg
      obtain ⟨q,hq,hq'⟩ := hc g hg
      exact ⟨_,List.mem_map_of_mem hq,(hs q hq).symm ▸
        (show g ∈ q.solutions ∩ S from ⟨hq',hg⟩)⟩
  rw [assemble_run]
  exact (GeneratorCoset.merge_correct rs (he.symm ▸ ht)).trans he

namespace Family

universe v

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {G X : Type v} [Group G] [DecidableEq X] {w : H →* Wreath G X}
  {D : Context F H V C} {t : ℕ} (A : Family D w t)
  (x y : V) (E : A.Choices x) (η : L →* H) (B B' : Finset X)

theorem assemble_cell
    (hc : ∀ l, (subsets w).act B (η l) = B' → ∃ q ∈ qs, l ∈ q.solutions)
    (hs : ∀ q ∈ qs, answers ((solve q).run service) = q.solutions ∩ A.cell x y E η B B') :
    answers ((assemble qs solve).run service) = A.cell x y E η B B' :=
  assemble_correct qs solve service _ (A.cell_ternary x y E η B B')
    (fun l h => hc l h.1) hs

end Family
end GI.Position.Batches
