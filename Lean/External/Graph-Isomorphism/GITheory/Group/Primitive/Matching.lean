module

public import GITheory.Group.Primitive.Count

@[expose] public section

/-!
# Matchings of distinguishing pairs

A maximal matching covers all edges by its endpoints. With both
degrees at most s, this bounds the number of edges by twice s times
the matching size. Diagonal witnesses require no matching search.
-/

namespace GI.Primitive

open scoped Classical

variable {X : Type*} [Fintype X]

theorem many_diagonal {R : X → X → Prop} {P : X → Prop}
    (hle : trials (Fintype.card X) ≤ count P) (h : ∀ x, P x → R x x) : Many R := by
  let f := fun x : X => (x,x)
  have hf : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  let m := (Finset.univ.filter P).image f
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · unfold m; rwa [Finset.card_image_of_injective _ hf]
  · intro p hp q hq he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (show p ∈ m from hp)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (show q ∈ m from hq)
    exact congrArg f he
  · intro p hp q hq he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (show p ∈ m from hp)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (show q ∈ m from hq)
    exact congrArg f he
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact h x (Finset.mem_filter.mp hx).2

theorem count_injection {Y : Type*} [Fintype Y] {P : X → Prop} {Q : Y → Prop}
    (f : X → Y) (h : ∀ x, P x → Q (f x)) (hi : ∀ x, P x → ∀ y, P y → f x = f y → x = y) :
    count P ≤ count Q := by
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy
    exact hi x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2

private theorem conflict_bound (R : X → X → Prop) (p : X × X) :
    count (fun q : X × X => R q.1 q.2 ∧ (q.1 = p.1 ∨ q.2 = p.2)) ≤
      count (R p.1) + count (fun x => R x p.2) := by
  let A := fun q : X × X => R q.1 q.2 ∧ q.1 = p.1
  let B := fun q : X × X => R q.1 q.2 ∧ q.2 = p.2
  refine (count_mono (Q := fun q => A q ∨ B q) ?_).trans
    ((count_union A B).trans (Nat.add_le_add ?_ ?_))
  · rintro q ⟨hr, h | h⟩
    · exact Or.inl ⟨hr,h⟩
    · exact Or.inr ⟨hr,h⟩
  · apply count_injection Prod.snd
    · rintro q ⟨hr, he⟩
      exact he ▸ hr
    · intro q hq t ht he
      exact Prod.ext (hq.2.trans ht.2.symm) he
  · apply count_injection Prod.fst
    · rintro q ⟨hr, he⟩
      exact he ▸ hr
    · intro q hq t ht he
      exact Prod.ext he (hq.2.trans ht.2.symm)

theorem many_of_dense (R : X → X → Prop) (s : ℕ) (hs : 0 < s)
    (hrow : ∀ x, count (R x) ≤ s) (hcol : ∀ y, count (fun x => R x y) ≤ s)
    (hd : Fintype.card X * s ≤ 4 * count (fun p : X × X => R p.1 p.2))
    (hn : 2^96 < Fintype.card X) : Many R := by
  let D := {m : Finset (X × X) | Set.InjOn Prod.fst (m : Set (X × X)) ∧
    Set.InjOn Prod.snd (m : Set (X × X)) ∧ ∀ p ∈ m, R p.1 p.2}
  obtain ⟨m, ⟨ha,hb,hr⟩, hmax⟩ := (Set.toFinite D).exists_maximal ⟨∅, by simp [D]⟩
  refine ⟨m, trials_of_linear hn ?_, ha, hb, hr⟩
  let conflict (p : m) (q : X × X) := R q.1 q.2 ∧ (q.1 = p.val.1 ∨ q.2 = p.val.2)
  have hcov (q : X × X) (hq : R q.1 q.2) : ∃ p : m, conflict p q := by
    by_contra hnone
    have hn (p) (hp : p ∈ m) : q.1 ≠ p.1 ∧ q.2 ≠ p.2 :=
      not_or.mp (fun h => hnone ⟨⟨p,hp⟩, hq, h⟩)
    have hq' : q ∉ (m : Set (X × X)) := fun h => (hn q h).1 rfl
    have hin : insert q m ∈ D := by
      simp only [D, Set.mem_ofPred_eq, Finset.coe_insert, Set.injOn_insert hq']
      refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩, ?_⟩
      · rintro ⟨p,hp,he⟩; exact (hn p hp).1 he.symm
      · rintro ⟨p,hp,he⟩; exact (hn p hp).2 he.symm
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | h
        · exact hq
        · exact hr p h
    exact hq' (hmax hin (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  have hcount := count_of_covered conflict hcov
  have hup (p : m) : count (conflict p) ≤ 2*s :=
    (conflict_bound R p.val).trans ((Nat.add_le_add (hrow _) (hcol _)).trans (two_mul _).symm.le)
  have he := hcount.trans (Finset.sum_le_sum (fun p _ => hup p))
  rw [sum_const_card, Fintype.card_coe] at he
  apply Nat.le_of_mul_le_mul_right _ hs
  exact hd.trans ((Nat.mul_le_mul_left 4 he).trans (by ring_nf; exact le_rfl))

end GI.Primitive
