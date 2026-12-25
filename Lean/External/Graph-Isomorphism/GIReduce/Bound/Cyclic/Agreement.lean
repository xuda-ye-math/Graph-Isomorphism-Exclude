module

public import GIReduce.Bound.Small.Local
public import GITheory.Bound.Cyclic.Cover

@[expose] public section

/-!
# Imposing an additional equality on a correlated pair coset

A failed comparison leaves no pairs to test. Otherwise the full
correlated answer, compressed in the product group, is passed to the
next comparison. Projecting to either component before all tests would
lose this correlation.
-/

namespace GI.Faithful.Positions

open GI.Position GI.Position.Batches GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {S G X P : Type} [Group S] [Group G] [Fintype X] [DecidableEq X]
    [Fintype P] [DecidableEq P] [DecidableEq S] {w : S →* Wreath G X}
    (R : Domain w P) (D : Tables.Subset.Domain X) (r : Report (S × S))

def filterPairs : Report (S × S) :=
  match r.answer with
  | none => ⟨none,r.visits⟩
  | some p =>
    let y := compute R D (member R) (Fintype.card X) Finset.univ p
    ⟨BudgetTest.shorten (member R) y.answer,r.visits + y.visits⟩

theorem filterPairs_exact :
    answers (filterPairs R D r).answer =
      {z | z ∈ answers r.answer ∧ w z.1 = w z.2} := by
  unfold filterPairs
  cases h : r.answer with
  | none =>
    ext z
    exact iff_of_false id (fun he => he.1)
  | some p =>
    have he := (compute_spec R D (member R) (member_spec R) (Fintype.card X)
      Finset.univ Finset.card_univ.le).1 p (root_ready w _)
    dsimp only
    rw [BudgetTest.shorten_exact _ (member_spec R),he]
    ext z
    exact and_congr_right fun _ => agreement w z

theorem filterPairs_visits :
    (filterPairs R D r).visits ≤ r.visits + 2 ^ (6 * Fintype.card X) := by
  unfold filterPairs
  cases r.answer with
  | none => exact Nat.le_add_right _ _
  | some p =>
    have he := (compute_spec R D (member R) (member_spec R) (Fintype.card X)
      Finset.univ Finset.card_univ.le).2 p (root_ready w _)
    rw [Finset.card_univ] at he
    exact Nat.add_le_add_left he _

theorem filterPairs_length {Y : Type} [Finite Y] (φ : S →* Equiv.Perm Y)
    (hi : Function.Injective φ) {p : GeneratorCoset (S × S)}
    (h : (filterPairs R D r).answer = some p) :
    p.generators.length ≤ (Nat.card Y + Nat.card Y) ^ 2 := by
  have : Finite S := Finite.of_injective _ hi
  let ψ := (Equiv.Perm.sumCongrHom Y Y).comp (φ.prodMap φ)
  have hψ : Function.Injective ψ :=
    Equiv.Perm.sumCongrHom_injective.comp (hi.prodMap hi)
  unfold filterPairs at h
  cases hs : r.answer <;> rw [hs] at h
  · contradiction
  · obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← Nat.card_sum,sq]
    exact compressWith_length ψ hψ (member_spec R) z.generators

end GI.Faithful.Positions
