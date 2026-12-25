module

public import GITheory.Group.Primitive.TripleCount
public import Mathlib.Data.Finite.Perm

@[expose] public section

/-!
# A family normalizing a doubly but not triply transitive subgroup

A small orbit of distinct triples exists. A normalizing permutation
sends it to another such orbit. After matching the first two letters,
only the third letter is needed to specify this orbit. Each fiber of
this choice is separated by the same witnesses.
-/

namespace GI.Primitive

open scoped Classical

variable {X : Type*} {H : Subgroup (Equiv.Perm X)}

def orbit3 (H : Subgroup (Equiv.Perm X)) (a b c x y z : X) : Prop :=
  ∃ g : H, g.val a = x ∧ g.val b = y ∧ g.val c = z

/-- The normalizer's action preserves the equivalence of two triples. -/
def Respects (H : Subgroup (Equiv.Perm X)) (f : Equiv.Perm X) : Prop :=
  ∀ a b c x y z, orbit3 H a b c x y z ↔ orbit3 H (f a) (f b) (f c) (f x) (f y) (f z)

variable {a b c x y z u v w : X}

theorem orbit3_refl : orbit3 H a b c a b c := ⟨1,rfl,rfl,rfl⟩

theorem orbit3_symm (h : orbit3 H a b c x y z) : orbit3 H x y z a b c := by
  obtain ⟨g,rfl,rfl,rfl⟩ := h
  exact ⟨g⁻¹, g.val.symm_apply_apply a, g.val.symm_apply_apply b, g.val.symm_apply_apply c⟩

theorem orbit3_trans (h : orbit3 H a b c x y z) (k : orbit3 H x y z u v w) :
    orbit3 H a b c u v w := by
  obtain ⟨g,rfl,rfl,rfl⟩ := h
  obtain ⟨l,rfl,rfl,rfl⟩ := k
  exact ⟨l*g,rfl,rfl,rfl⟩

theorem orbit3_ternary (H : Subgroup (Equiv.Perm X)) (h : Distinct a b c) :
    Ternary H (orbit3 H a b c) where
  distinct _ _ _ hr := by
    obtain ⟨g,rfl,rfl,rfl⟩ := hr
    exact ⟨g.val.injective.ne h.1, g.val.injective.ne h.2.1, g.val.injective.ne h.2.2⟩
  invariant g x y z := by
    have he : orbit3 H x y z (g.val x) (g.val y) (g.val z) := ⟨g,rfl,rfl,rfl⟩
    exact ⟨fun h => orbit3_trans h he, fun h => orbit3_trans h (orbit3_symm he)⟩

variable [Fintype X]

theorem small_orbit (hd : Double H) (hnt : ¬ Triple H) :
    ∃ a b c : X, Distinct a b c ∧
      2 * count (orbit3 H a b c a b) ≤ Fintype.card X := by
  unfold Triple at hnt
  push Not at hnt
  obtain ⟨a,b,c,x,y,z,ha,hx,hne⟩ := hnt
  have hnot : ¬ orbit3 H a b c x y z := by
    rintro ⟨g,hg,hg',hg''⟩
    exact hne g hg hg' hg''
  have hle : count (orbit3 H a b c a b) + count (orbit3 H x y z a b) ≤ Fintype.card X :=
    count_disjoint (fun _ h h' => hnot (orbit3_trans h (orbit3_symm h')))
  rw [(orbit3_ternary H hx).uniform hd ha.1 hx.1] at hle
  by_cases hs : 2 * count (orbit3 H a b c a b) ≤ Fintype.card X
  · exact ⟨a,b,c,ha,hs⟩
  · exact ⟨x,y,z,hx,by omega⟩

theorem card_fibers {A : Type*} [Finite A] (p : A → X) (k : ℕ)
    (hk : ∀ x, Nat.card {a // p a = x} ≤ k) : Nat.card A ≤ Fintype.card X * k := by
  let _ := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := p) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [← sum_const_card]
  apply Finset.sum_le_sum
  intro x _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hk x

theorem order_double_large {A : Type*} [Finite A] (f : A → Equiv.Perm X)
    (hf : Function.Injective f) (hd : Double H) (hnt : ¬ Triple H)
    (hn : 2^96 < Fintype.card X) (hr : ∀ i, Respects H (f i)) :
    Nat.card A ≤ Fintype.card X * 2^(2 * Fintype.card X) := by
  obtain ⟨a,b,c,ha,hs⟩ := small_orbit hd hnt
  let R := orbit3 H a b c
  have ht := orbit3_ternary H ha
  have hp : 0 < count (R a b) := count_pos (x := c) orbit3_refl
  have hchoose (i : A) : ∃ z, orbit3 H (f i a) (f i b) (f i c) a b z := by
    obtain ⟨g,hx,hy⟩ := hd ((f i).injective.ne ha.1) ha.1
    exact ⟨_,g,hx,hy,rfl⟩
  choose p hchoose using hchoose
  have he (i : A) (x y z : X) : R x y z ↔ orbit3 H a b (p i) (f i x) (f i y) (f i z) := by
    rw [show R x y z = _ from propext (hr i a b c x y z)]
    exact ⟨orbit3_trans (orbit3_symm (hchoose i)), orbit3_trans (hchoose i)⟩
  apply card_fibers p
  intro z
  let B := {i // p i = z}
  apply order_of_many (fun i : B => f i.val) (hf.comp Subtype.val_injective) _
    (ht.many hd ha.1 hp hs hn)
  intro i j u v x y hw hx hy hu
  have h := (he i.val x y u).mp hw.1
  rw [hx,hy,hu,i.property.trans j.property.symm] at h
  exact hw.2 ((he j.val _ _ _).mpr h)

theorem order_double_normalizer {A : Type*} [Finite A] (f : A → Equiv.Perm X)
    (hf : Function.Injective f) (hd : Double H) (hnt : ¬ Triple H)
    (hr : ∀ i, Respects H (f i)) : Nat.card A ≤ 2^(96 * Fintype.card X) := by
  let n := Fintype.card X
  by_cases hn : 2^96 < n
  · refine (order_double_large f hf hd hnt hn hr).trans ?_
    exact (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le).trans
      (by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); unfold n; omega)
  · refine (Nat.card_le_card_of_injective f hf).trans ?_
    rw [Nat.card_perm, Nat.card_eq_fintype_card, pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (le_of_not_gt hn) _)

end GI.Primitive
