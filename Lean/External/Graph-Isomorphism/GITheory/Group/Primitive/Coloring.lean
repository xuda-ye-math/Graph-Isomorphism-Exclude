module

public import GITheory.Group.Primitive.Bounds
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Independent witnesses in two colorings

Color both copies of a finite set independently. A matching of k
ordered pairs gives k independent opportunities for the two colors
to equal a prescribed value. Counting the exceptional colorings and
summing over all ordered pairs and colors gives one good coloring.
-/

namespace GI.Primitive

variable {X ι : Type*} [Fintype X] [Fintype ι]

def Many (R : X → X → Prop) : Prop :=
  ∃ m : Finset (X × X), trials (Fintype.card X) ≤ m.card ∧
    Set.InjOn Prod.fst (m : Set (X × X)) ∧ Set.InjOn Prod.snd (m : Set (X × X)) ∧
    ∀ p ∈ m, R p.1 p.2

abbrev Painting (X : Type*) (h : ℕ) := X → Fin h × Fin h

/-- An injection records one constrained color pair per edge and the
two sets of unused colors separately. -/
theorem avoid_count {h : ℕ} (i : Fin h) (a b : ι → X)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (S : Finset (Painting X h))
    (hS : ∀ c ∈ S, ∀ j, ((c (a j)).1, (c (b j)).2) ≠ (i,i)) :
    S.card ≤ (h*h-1)^(Fintype.card ι) * (h*h)^(Fintype.card X - Fintype.card ι) := by
  classical
  let C := {p : Fin h × Fin h // p ≠ (i,i)}
  let A := (Set.range a)ᶜ
  let B := (Set.range b)ᶜ
  let f : S → (ι → C) × (A → Fin h) × (B → Fin h) := fun c =>
    ⟨fun j => ⟨((c.val (a j)).1, (c.val (b j)).2), hS c.val c.property j⟩,
      fun x => (c.val x.val).1, fun x => (c.val x.val).2⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext z
    apply Prod.ext
    · by_cases hz : z ∈ Set.range a
      · obtain ⟨j, rfl⟩ := hz
        exact congrArg (fun t => (t : C).val.1) (congrFun (congrArg Prod.fst he) j)
      · exact congrFun (congrArg (fun t => t.2.1) he) (⟨z, hz⟩ : A)
    · by_cases hz : z ∈ Set.range b
      · obtain ⟨j, rfl⟩ := hz
        exact congrArg (fun t => (t : C).val.2) (congrFun (congrArg Prod.fst he) j)
      · exact congrFun (congrArg (fun t => t.2.2) he) (⟨z, hz⟩ : B)
  have hc : Fintype.card C = h*h-1 := by
    unfold C
    rw [Fintype.card_subtype_compl (fun p => p = (i,i)), Fintype.card_prod, Fintype.card_fin]
    simp
  have hA : Fintype.card A = Fintype.card X - Fintype.card ι := by
    unfold A; rw [Fintype.card_compl_set, ← Fintype.card_congr (Equiv.ofInjective a ha)]
  have hB : Fintype.card B = Fintype.card X - Fintype.card ι := by
    unfold B; rw [Fintype.card_compl_set, ← Fintype.card_congr (Equiv.ofInjective b hb)]
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, hc, hA, hB, Fintype.card_fin, ← mul_pow] at hle
  exact hle

theorem bad_bound (R : X → X → Prop) (hm : Many R) (i : Fin (height (Fintype.card X)))
    (S : Finset (Painting X (height (Fintype.card X))))
    (hS : ∀ c ∈ S, ∀ x y, R x y → ((c x).1, (c y).2) ≠ (i,i)) :
    let h := height (Fintype.card X)
    2^(3*h) * S.card ≤ (h*h)^Fintype.card X := by
  obtain ⟨m, hk, ha, hb, hr⟩ := hm
  have h := avoid_count i (fun p : m => p.val.1) (fun p : m => p.val.2)
    ha.injective hb.injective S (fun c hc p => hS c hc _ _ (hr p.val p.property))
  have hle := Fintype.card_le_of_injective (fun p : m => p.val.1) ha.injective
  rw [Fintype.card_coe] at hle h
  exact (Nat.mul_le_mul_left _ h).trans (miss_many hk hle)

theorem good_painting (R : X → X → X → X → Prop)
    (hm : ∀ u v, u ≠ v → Many (R u v)) :
    ∃ c : Painting X (height (Fintype.card X)), ∀ u v, u ≠ v →
      ∀ i, ∃ x y, R u v x y ∧ ((c x).1, (c y).2) = (i,i) := by
  classical
  let n := Fintype.card X
  let h := height n
  let E := (X × X) × Fin h
  let bad (e : E) : Finset (Painting X h) := Finset.univ.filter fun c =>
    e.1.1 ≠ e.1.2 ∧ ∀ x y, R e.1.1 e.1.2 x y → ((c x).1, (c y).2) ≠ (e.2,e.2)
  have hb (e : E) : 2^(3*h) * (bad e).card ≤ (h*h)^n := by
    by_cases he : e.1.1 ≠ e.1.2
    · exact bad_bound _ (hm _ _ he) e.2 (bad e) (fun _ hc => (Finset.mem_filter.mp hc).2.2)
    · simp [bad, he]
  have he : Fintype.card E = (n*n)*h := by
    unfold E
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have ht : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Painting X h)).card := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(3*h))
    rw [Finset.card_univ, show Fintype.card (Painting X h) = (h*h)^n from by
      unfold Painting; rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ Finset.card_biUnion_le) ?_
    rw [Finset.mul_sum]
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun e _ => hb e)) ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, he]
    exact Nat.mul_lt_mul_of_pos_right (event_bound n)
      (Nat.pow_pos (Nat.mul_pos (height_pos _) (height_pos _)))
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  refine ⟨c, ?_⟩
  intro u v huv i
  by_contra! hmiss
  exact hc (Finset.mem_biUnion.mpr ⟨((u,v),i), Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hmiss⟩⟩)

end GI.Primitive
