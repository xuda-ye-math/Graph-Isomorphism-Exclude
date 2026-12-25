module

public import GIMachine.Quartic.Affine.Nonunit.Find
public import GIReduce.Algebra.Finite.Nonunit.Rows

@[expose] public section

/-!
# Detecting the first nonzero vector in a list

The criterion uses only probe values. Separation converts the existential
probe test to the complement of the zero-row test.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open GI.FiniteAlgebra Formula Elimination First.Image

theorem seen_iff {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (d : Coordinates (ZMod p) V) (x : V) :
    (d.tests.any fun t => decide (t x ≠ 0)) = true ↔ x ≠ 0 := by
  simp only [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨t,_,ht⟩ he
    exact ht (he.symm ▸ map_zero t)
  · intro hn
    by_contra h
    push Not at h
    exact hn (d.separates x h)

set_option maxHeartbeats 800000 in
theorem witness {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (d : ∀ a, Coordinates (ZMod (p a)) (V a)) (xs : ∀ a, List (V a))
    (hc : Num Γ (fun a => (d a).tests.length))
    (hx : Word Γ (fun a => rows (d a).tests (xs a))) :
    Word Γ (fun a => result (d a).tests (GI.FiniteAlgebra.Nonunit.witness (d a) (xs a))) := by
  let q := fun a (x : V a) => (d a).tests.any fun t => decide (t x ≠ 0)
  let k := fun a => (xs a).length
  apply findRow (cs := fun a => (d a).tests) xs q hc hx
  have h := is_zero (Γ := Γ.bindFin k) (p := fun z => p z.1) (V := fun z => V z.1)
    (fun z => d z.1) (fun z => (xs z.1).get z.2) (all_rows hc hx)
  exact (bit_not h).congr fun z => by simp only [q,seen_iff,ne_eq]

end GI.RAM.Quartic.Nonunit
