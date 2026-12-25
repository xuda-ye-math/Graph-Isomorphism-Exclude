module

public import GIReduce.Bound.Window.Restore
public import GIReduce.Bound.Cyclic.Graph
public import GITheory.Bound.Small.Both

@[expose] public section

/-!
# Filtering a right coset by a binary string in a nonfaithful image

Compress in the image before asking the question. Lift through the
subgroup of the actual input coset and shorten on the original domain.
-/

namespace GI.LogSquared.Filter
open GI.Faithful GI.Faithful.Window
open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {G : Type} [Group G] {s n : ℕ} (a : GeneratorCoset G)
    (π : G →* Perm n) (colour : Fin n → Bool)

abbrev task : Task where
  n := n
  gens := compressWith (Relative.member (MonoidHom.id (Perm n))) (a.generators.map π)
  shift := (π a.rep)⁻¹
  mark := colour

theorem small : (task a π colour).gens.length ≤ n^2 := by
  have h := compressWith_length (MonoidHom.id (Perm n)) Function.injective_id
    (Relative.correct (MonoidHom.id (Perm n)) Function.injective_id) (a.generators.map π)
  rw [Nat.card_fin,← sq] at h
  exact h

theorem image {r : (task a π colour).Reply} (hr : (task a π colour).Valid r) (v : Perm n) :
    v ∈ (GeneratorCoset.interpret r).solutions ↔
      v ∈ π '' a.solutions ∧ (task a π colour).Matches v := by
  rw [Task.to_right _ hr,← GeneratorCoset.project_correct]
  change v ∈ RightSet (listGroup (compressWith _ (a.generators.map π))) (π a.rep)⁻¹⁻¹ ∧ _ ↔ _
  rw [inv_inv,listGroup_compressWith (Relative.correct (MonoidHom.id (Perm n)) Function.injective_id)]
  rfl

variable (ι : G →* Perm s) (hi : Function.Injective ι)

def lifts := Lifts.compute ι (MonoidHom.id _) hi Function.injective_id π a.generators

variable [DecidableEq G]

def restore (r : (task a π colour).Reply) :=
  BudgetTest.shorten (Relative.member ι) ((lifts a π ι hi).pullAnswer a.rep r)

theorem length {r : (task a π colour).Reply} {z : GeneratorCoset G}
    (h : restore a π colour ι hi r = some z) : z.generators.length ≤ s^2 := by
  have : Finite G := Finite.of_injective ι hi
  obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp h
  have e := compressWith_length ι hi (Relative.correct _ hi) u.generators
  rw [Nat.card_fin,← sq] at e
  exact e

theorem correct {r : (task a π colour).Reply} (hr : (task a π colour).Valid r) (z : G) :
    z ∈ answers (restore a π colour ι hi r) ↔
      z ∈ a.solutions ∧ (task a π colour).Matches (π z) := by
  have hs : (GeneratorCoset.interpret r).solutions ⊆ π '' a.solutions :=
    fun v hv => ((image a π colour hr v).mp hv).1
  rw [restore,BudgetTest.shorten_exact _ (Relative.correct _ hi)]
  change z ∈ (GeneratorCoset.interpret ((lifts a π ι hi).pullAnswer a.rep r)).solutions ↔ _
  rw [Lifts.pullAnswer_exact _ _ _ hs]
  change z ∈ a.solutions ∧ π z ∈ (GeneratorCoset.interpret r).solutions ↔ _
  rw [image a π colour hr]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,Set.mem_image_of_mem _ h.1,h.2⟩⟩

end GI.LogSquared.Filter
