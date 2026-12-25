module

public import GITheory.Group.Primitive.Coloring

@[expose] public section

/-!
# From many distinguishing witnesses to a small base

The union of a smallest pair of equal-index color classes contains a
witness for every ordered pair. A family of permutations separated by
these witnesses injects into its restrictions to this small set.
-/

namespace GI.Primitive

variable {X : Type*} [Fintype X]

theorem small_class {h : ℕ} (hp : 0 < h) (c : Painting X h) :
    ∃ i : Fin h, ∃ s : Finset X, h * s.card ≤ 2 * Fintype.card X ∧
      ∀ x, (c x).1 = i ∨ (c x).2 = i → x ∈ s := by
  classical
  let a (i : Fin h) := Finset.univ.filter fun x => (c x).1 = i
  let b (i : Fin h) := Finset.univ.filter fun x => (c x).2 = i
  have ha : ∑ i, (a i).card = Fintype.card X := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun x => (c x).1)
      (fun x _ => Finset.mem_univ _)).symm
  have hb : ∑ i, (b i).card = Fintype.card X := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun x => (c x).2)
      (fun x _ => Finset.mem_univ _)).symm
  have hsum : ∑ i : Fin h, h * ((a i).card + (b i).card) ≤
      ∑ _ : Fin h, 2 * Fintype.card X := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ha, hb, Finset.sum_const,
      smul_eq_mul, Finset.card_univ, Fintype.card_fin, two_mul]
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le
    ⟨(⟨0,hp⟩ : Fin h), Finset.mem_univ _⟩ hsum
  refine ⟨i, a i ∪ b i, (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans hi, ?_⟩
  intro x hx
  simpa [a,b] using hx

theorem small_set (R : X → X → X → X → Prop)
    (hm : ∀ u v, u ≠ v → Many (R u v)) :
    ∃ s : Finset X, height (Fintype.card X) * s.card ≤ 2 * Fintype.card X ∧
      ∀ u v, u ≠ v → ∃ x ∈ s, ∃ y ∈ s, R u v x y := by
  obtain ⟨c, hc⟩ := good_painting R hm
  obtain ⟨i, s, hs, hi⟩ := small_class (height_pos _) c
  refine ⟨s, hs, ?_⟩
  intro u v hne
  obtain ⟨x, y, hr, he⟩ := hc u v hne i
  exact ⟨x, hi x (Or.inl (congrArg Prod.fst he)), y, hi y (Or.inr (congrArg Prod.snd he)), hr⟩

theorem order_of_many {A : Type*} (f : A → Equiv.Perm X) (hf : Function.Injective f)
    (R : X → X → X → X → Prop) (hm : ∀ u v, u ≠ v → Many (R u v))
    (hsep : ∀ g h u v x y, R u v x y → f g x = f h x → f g y = f h y → f g u ≠ f h v) :
    Nat.card A ≤ 2^(2 * Fintype.card X) := by
  obtain ⟨s, hs, hhit⟩ := small_set R hm
  let r : A → s → X := fun g x => f g x.val
  have hi : Function.Injective r := by
    intro g h he
    apply hf
    ext u
    let v := (f h).symm (f g u)
    have huv : f g u = f h v := ((f h).apply_symm_apply _).symm
    by_cases hu : u = v
    · exact huv.trans (congrArg (f h) hu.symm)
    obtain ⟨x, hx, y, hy, hr⟩ := hhit u v hu
    exact False.elim (hsep g h u v x y hr (congrFun he ⟨x,hx⟩) (congrFun he ⟨y,hy⟩) huv)
  refine (Nat.card_le_card_of_injective r hi).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Nat.pow_le_pow_left (height_bound _).le _).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hs)

end GI.Primitive
