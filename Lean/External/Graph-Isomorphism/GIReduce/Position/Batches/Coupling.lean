module

public import GIReduce.Position.Budget.Child

@[expose] public section

/-!
# Restoring the actual group in a transporter branch

Intersect each nonempty independent candidate coset with the projected
branch. Every successful intersection lies in the image of the actual
group, so lifting its generators and representative requires no new
kernel generators. Only the final union needs ternary closure.
-/

namespace GI.Position.Batches.Coupling

open GI.FiniteAlgebra.Transport BudgetTest

variable {L H P : Type*} [Group L] [Group H]

structure Pair (H : Type*) where
  left : GeneratorCoset H
  right : GeneratorCoset H

namespace Pair

variable (q : Pair H)

def solutions : Set H := q.left.solutions ∩ q.right.solutions

theorem ternary : TernaryClosed q.solutions :=
  (rightSet_ternary _ _).inter (rightSet_ternary _ _)

structure Reply where
  answer : Option (GeneratorCoset H)
  sound : answers answer = q.solutions
  short : Short answer

theorem reply_exists [Finite H] : Nonempty q.Reply := by
  obtain ⟨a,ha,hs⟩ := short_answer q.ternary
  exact ⟨a,ha,hs⟩

end Pair

variable (η : L →* H)

section Recover

variable [Fintype P] [DecidableEq P] (ρ : RightAction H P) (ps : List P) (ls : List L)

def recover : H → L :=
  Paired.lift (ρ.comap η) ρ ps ps (ls.map fun l => (l,η l))

theorem recover_left (hη : Function.Injective η) (hρ : Function.Injective ρ.toPerm)
    (hp : ∀ i, i ∈ ps) (hl : listGroup ls = ⊤) :
    Function.LeftInverse (recover η ρ ps ls) η := by
  have hf : Function.Injective (ρ.comap η).toPerm := by
    intro g h he
    apply hη
    apply hρ
    ext i
    have he' := congrArg (fun u : Equiv.Perm P => u i) he
    simpa only [RightAction.toPerm_apply,RightAction.comap_act,map_inv] using he'
  let gs := ls.map fun l => (l,η l)
  have hg : listGroup gs = equalPairs η (MonoidHom.id H) := by
    refine paired_graph η _ ?_ ?_
    · intro z hz
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
      rfl
    · simpa [gs,Function.comp_def]
  intro g
  apply hη
  exact Paired.lift_correct _ _ _ _ hp hp hf hρ gs hg (η g) ⟨g,rfl⟩

end Recover

variable (r : H → L) (q : GeneratorCoset L) (cs : List (GeneratorCoset H))
  (service : ∀ p : Pair H, p.Reply)

def pull (a : Option (GeneratorCoset H)) : Option (GeneratorCoset L) :=
  a.map (GeneratorCoset.lift r [])

theorem pull_exact (hr : Function.LeftInverse r η) (a : Option (GeneratorCoset H))
    (ha : answers a ⊆ Set.range η) :
    answers (pull r a) = η ⁻¹' answers a := by
  cases a with
  | none => rfl
  | some b =>
    apply GeneratorCoset.lift_correct η r [] b _ _ ha
    · rw [η.ker_eq_bot hr.injective]
      simp [listGroup]
    · rintro _ ⟨l,rfl⟩
      rw [hr l]

def issue (c : GeneratorCoset H) : Pair H := ⟨q.project η,c⟩

theorem issue_iff (hr : Function.LeftInverse r η) (c : GeneratorCoset H) (l : L) :
    l ∈ answers (pull r (service (issue η q c)).answer) ↔
      l ∈ q.solutions ∧ η l ∈ c.solutions := by
  have hs := (service (issue η q c)).sound
  change _ = (q.project η).solutions ∩ c.solutions at hs
  rw [GeneratorCoset.project_correct] at hs
  have ha : answers (service (issue η q c)).answer ⊆ Set.range η := by
    rw [hs]
    exact fun _ h => Set.image_subset_range η _ h.1
  rw [pull_exact η r hr _ ha,hs,Set.mem_preimage,Set.mem_inter_iff]
  exact and_congr_left' ⟨fun ⟨_,hg,h⟩ => hr.injective h ▸ hg,fun h => ⟨_,h,rfl⟩⟩

def join : Query (Pair.Reply (H := H)) (Option (GeneratorCoset L)) :=
  (Query.collectAt (fun _ z => z.answer) (issue η q) cs).bind fun ps =>
    .done (GeneratorCoset.merge (ps.map fun z => pull r z.2))

theorem join_requests : (join η r q cs).requests service = cs.map (issue η q) := by
  rw [join,Query.requests_bind,Query.collectAt_requests,Query.requests,List.append_nil]

theorem join_correct (hr : Function.LeftInverse r η) (S : Set L)
    (hs : TernaryClosed S)
    (he : ∀ l ∈ q.solutions, (∃ c ∈ cs, η l ∈ c.solutions) ↔ l ∈ S) :
    answers ((join η r q cs).run service) = q.solutions ∩ S := by
  let ls := cs.map fun c => pull r (service (issue η q c)).answer
  have hu : (⋃ a ∈ ls, answers a) = q.solutions ∩ S := by
    ext l
    rw [Set.mem_iUnion₂,Set.mem_inter_iff]
    constructor
    · rintro ⟨a,ha,hl⟩
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
      obtain ⟨h₁,h₂⟩ := (issue_iff η r q service hr c l).mp hl
      exact ⟨h₁,(he _ h₁).mp ⟨c,hc,h₂⟩⟩
    · rintro ⟨h₁,h₂⟩
      obtain ⟨c,hc,hη⟩ := (he _ h₁).mpr h₂
      exact ⟨_,List.mem_map_of_mem hc,(issue_iff η r q service hr c l).mpr ⟨h₁,hη⟩⟩
  have ht : TernaryClosed (⋃ a ∈ ls, answers a) :=
    hu.symm ▸ (rightSet_ternary _ _).inter hs
  rw [join,Query.run_bind,Query.collectAt_run,Query.run,List.map_map]
  exact (GeneratorCoset.merge_correct ls ht).trans hu

end GI.Position.Batches.Coupling
