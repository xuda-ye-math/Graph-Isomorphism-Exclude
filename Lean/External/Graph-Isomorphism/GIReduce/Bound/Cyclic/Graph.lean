module

public import GIReduce.Bound.Cyclic.Anchors
public import GIReduce.Bound.Cyclic.Agreement

@[expose] public section

/-!
# Testing the graph of an endomorphism on a coset

Lift the supplied coset to the subgroup known to contain all its
solutions. Compare each element with its prescribed partner. Return
the filtered coset in the original ambient group, preserving the
correlations of all retained elements.
-/

namespace GI.Faithful.CompareGraph

open GI.Position GI.Position.Batches GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {G T X P : Type} [Group G] [Group T] {A : Subgroup G}
    (a : GeneratorCoset G) (ha : a.solutions ⊆ A)

include ha in
theorem holds : listGroup a.generators ≤ A := by
  intro g hg
  have hr : g * a.rep ∈ a.solutions := by
    rw [GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
    exact hg
  have h := A.mul_mem (ha hr) (A.inv_mem (ha (mem_rightSet_self _ _)))
  rwa [mul_inv_cancel_right] at h

def typed : GeneratorCoset A where
  generators := Service.liftList A a.generators (holds a ha)
  rep := ⟨a.rep,ha (mem_rightSet_self _ _)⟩

theorem typed_iff (g : A) : g ∈ (typed a ha).solutions ↔ g.val ∈ a.solutions := by
  rw [typed,GeneratorCoset.solutions,mem_rightSet,Service.liftList_eq]
  rfl

variable [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [DecidableEq G]
    {w : A →* Wreath T X} (R : Domain w P) (D : Tables.Subset.Domain X) (δ : A →* A)

def pair : A →* A × A := (MonoidHom.id _).prod δ

def back (A : Subgroup G) := A.subtype.comp (MonoidHom.fst A A)

def checked : Report (A × A) :=
  Positions.filterPairs R D ⟨some ((typed a ha).project (pair δ)),0⟩

def run : Report G :=
  let z := checked a ha R D δ
  ⟨z.answer.map (GeneratorCoset.project (back A)),z.visits⟩

theorem run_exact :
    answers (run a ha R D δ).answer =
      {g | g ∈ a.solutions ∧ ∃ z : A, z.val = g ∧ w z = w (δ z)} := by
  have hproj (q : Option (GeneratorCoset (A × A))) :
      answers (q.map (GeneratorCoset.project (back A))) = back A '' answers q := by
    cases q with
    | none => exact (Set.image_empty _).symm
    | some v => exact GeneratorCoset.project_correct _ _
  rw [run,hproj,checked,Positions.filterPairs_exact]
  ext g
  constructor
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    change x ∈ ((typed a ha).project (pair δ)).solutions at hx
    rw [GeneratorCoset.project_correct] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨(typed_iff a ha z).mp hz, z,rfl,he⟩
  rintro ⟨hg,z,rfl,he⟩
  refine ⟨pair δ z,⟨?_,he⟩,rfl⟩
  change pair δ z ∈ ((typed a ha).project (pair δ)).solutions
  rw [GeneratorCoset.project_correct]
  exact ⟨z,(typed_iff a ha z).mpr hg,rfl⟩

theorem run_visits : (run a ha R D δ).visits ≤ 2 ^ (6 * Fintype.card X) := by
  have h := Positions.filterPairs_visits R D ⟨some ((typed a ha).project (pair δ)),0⟩
  rw [Nat.zero_add] at h
  exact h

theorem run_length {Y : Type} [Finite Y] (φ : A →* Equiv.Perm Y) (hi : Function.Injective φ)
    {b : GeneratorCoset G} (hb : (run a ha R D δ).answer = some b) :
    b.generators.length ≤ (Nat.card Y + Nat.card Y)^2 := by
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [GeneratorCoset.project,List.length_map]
  exact Positions.filterPairs_length R D _ φ hi hq

end GI.Faithful.CompareGraph
