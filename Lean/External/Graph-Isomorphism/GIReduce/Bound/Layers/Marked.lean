module

public import GIReduce.Bound.Layers.Capped
public import GIReduce.Bound.Cyclic.Graph

@[expose] public section

/-!
# Comparing an element and its partner on marked points

The partner map preserves the set of marked points. Put it first in
the pair to guarantee that each subset orbit is confined to that set.
Recover the second component after the test.
-/

namespace GI.Faithful.MarkedGraph

open GI.Position GI.Position.Batches GI.Position.Equalizer GI.FiniteAlgebra.Transport CompareGraph

variable {G T X P : Type} [Group G] [Group T] {A : Subgroup G}
    (a : GeneratorCoset G) (ha : a.solutions ⊆ A)
    [DecidableEq X] [Fintype P] [DecidableEq P] [DecidableEq G]
    {w : A →* Wreath T X} (R : Domain w P) (D : Tables.Subset.Domain X)
    (δ : A →* A) (I : Finset X)

def graph : A →* A × A := δ.prod (MonoidHom.id _)

def back (A : Subgroup G) := A.subtype.comp (MonoidHom.snd A A)

def checked : Report (A × A) :=
  boundedCompute R D (member R) I.card I ((typed a ha).project (graph δ))

def run : Report G :=
  let z := checked a ha R D δ I
  ⟨(BudgetTest.shorten (member R) z.answer).map (GeneratorCoset.project (back A)),z.visits⟩

variable [Fintype X] (hδ : ∀ z : A, (subsets w).act I (δ z) = I)

include hδ in
omit [Fintype X] [DecidableEq X] [DecidableEq G] in
theorem prepared : ready w I ((typed a ha).project (graph δ)) := by
  rw [ready,GeneratorCoset.project,listGroup_map]
  rintro _ ⟨z,_,rfl⟩
  exact hδ z

include hδ in
theorem run_exact :
    answers (run a ha R D δ I).answer =
      {g | g ∈ a.solutions ∧ ∃ z : A, z.val = g ∧ agrees w I (δ z,z)} := by
  have h := (bounded_spec R D (member R) (member_spec R) I.card I le_rfl).1 _
    (prepared a ha δ I hδ)
  have hproj (q : Option (GeneratorCoset (A × A))) :
      answers (q.map (GeneratorCoset.project (back A))) = back A '' answers q := by
    cases q with
    | none => exact (Set.image_empty _).symm
    | some v => exact GeneratorCoset.project_correct _ _
  rw [run,hproj,BudgetTest.shorten_exact _ (member_spec R),checked,h]
  ext g
  constructor
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    rw [GeneratorCoset.project_correct] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨(typed_iff a ha z).mp hz,z,rfl,he⟩
  rintro ⟨hg,z,rfl,he⟩
  refine ⟨graph δ z,⟨?_,he⟩,rfl⟩
  rw [GeneratorCoset.project_correct]
  exact ⟨z,(typed_iff a ha z).mpr hg,rfl⟩

include hδ in
theorem run_visits : (run a ha R D δ I).visits ≤ 2 ^ (6 * I.card) :=
  (bounded_spec R D (member R) (member_spec R) I.card I le_rfl).2 _
    (prepared a ha δ I hδ)

omit [Fintype X] in
theorem run_length {Y : Type} [Finite Y] (φ : A →* Equiv.Perm Y) (hi : Function.Injective φ)
    {b : GeneratorCoset G} (hb : (run a ha R D δ I).answer = some b) :
    b.generators.length ≤ (Nat.card Y + Nat.card Y)^2 := by
  have : Finite A := Finite.of_injective _ hi
  let ψ := (Equiv.Perm.sumCongrHom Y Y).comp (φ.prodMap φ)
  have hψ : Function.Injective ψ :=
    Equiv.Perm.sumCongrHom_injective.comp (hi.prodMap hi)
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hq
  rw [GeneratorCoset.project,List.length_map,← Nat.card_sum,sq]
  exact compressWith_length ψ hψ (member_spec R) z.generators

end GI.Faithful.MarkedGraph
