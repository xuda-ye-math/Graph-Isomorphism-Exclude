module

public import GITheory.Group.Splitting.Motion

@[expose] public section

/-!
# Linear minimum degree in a doubly transitive subgroup

Averaging the support charge shows that every nonidentity element
moves at least one sixteenth of the domain. We use only the uniform
constant, without optimizing it.
-/

namespace GI.Splitting

open Equiv Primitive

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Subgroup (Perm X)}

private theorem arithmetic {n m c a b r : ℕ}
    (hc : 0 < c) (hm : 4 ≤ m) (hb : b + 1 = m)
    (h : c*m ≤ c*3 + 3*a + m*r)
    (ha : n*a = b*(b*c)) (hr : n*r = b*c) : n+1 ≤ 16*m := by
  have h₀ : c*(n*m) ≤ c*(n*3 + (3*b + m)*b) := by
    calc c*(n*m) = n*(c*m) := by ring
         _ ≤ n*(c*3 + 3*a + m*r) := Nat.mul_le_mul_left _ h
         _ = c*(n*3) + 3*(n*a) + m*(n*r) := by ring
         _ = _ := by rw [ha,hr]; ring
  have he := Nat.le_of_mul_le_mul_left h₀ hc
  have h1 : 3*b + m ≤ 4*m := by omega
  have h2 : (3*b + m)*b ≤ 4*m*b := Nat.mul_le_mul_right _ h1
  have h3 : b ≤ 3*(m-3) := by omega
  have h4 := Nat.mul_le_mul_left (4*m) h3
  have h5 : n * (m-3) ≤ 12*m * (m-3) := by
    rw [Nat.mul_sub]
    have h6 : 4*m*(3*(m-3)) = 12*m*(m-3) := by ring
    omega
  have : n ≤ 12*m := Nat.le_of_mul_le_mul_right h5 (by omega)
  omega

theorem minimal_motion (hd : Double H) (hna : ¬ alternatingGroup X ≤ H)
    {a : Perm X} (ha : a ∈ H) (hn : a ≠ 1)
    (hm : ∀ b ∈ H, b ≠ 1 → a.support.card ≤ b.support.card) :
    Fintype.card X ≤ 16 * a.support.card := by
  classical
  have hm4 := support_four hd hna ha hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < a.support.card by omega)
  let D := Finset.univ.erase x
  let A := a.support.erase x
  let G := fix H x
  let := Fintype.ofFinite G
  let w := fun (y : X) (g : G) => if move y g ∈ A then (1 : ℕ) else 0
  have hc : ∀ y ≠ x, D.card * (∑ g : G, w y g) = A.card * Fintype.card G := by
    intro y hy
    exact proportional _ (moves_uniform hd hy)
      (Finset.erase_subset_erase _ (Finset.subset_univ _))
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun (g : G) _ => charge ha hx hm g)
  change (∑ _ : G, a.support.card) ≤ ∑ g : G,
    (3 + 3 * (∑ y ∈ A, w y g) + a.support.card * w (a x) g) at hs
  rw [sum_const_card, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_card,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hs
  have he : D.card+1 = Fintype.card X := by
    simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ x)
  rw [← he]
  refine arithmetic Fintype.card_pos hm4 (Finset.card_erase_add_one hx) hs ?_
    (hc _ (Perm.mem_support.mp hx))
  rw [Finset.mul_sum]
  calc
    _ = ∑ _ ∈ A, A.card * Fintype.card G :=
      Finset.sum_congr rfl fun y hy => hc y (Finset.mem_erase.mp hy).1
    _ = _ := by simp [A]

theorem minimum_degree (hd : Double H) (hna : ¬ alternatingGroup X ≤ H)
    {a : Perm X} (ha : a ∈ H) (hn : a ≠ 1) :
    Fintype.card X ≤ 16 * a.support.card := by
  classical
  let F := Finset.univ.filter fun g : Perm X => g ∈ H ∧ g ≠ 1
  have hm : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, hn⟩
  obtain ⟨b,hb,hle⟩ := Finset.exists_min_image F (fun g => g.support.card) ⟨a,hm⟩
  obtain ⟨hb,hb'⟩ := (Finset.mem_filter.mp hb).2
  exact (minimal_motion hd hna hb hb' (fun g hg h =>
    hle _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,h⟩))).trans
      (Nat.mul_le_mul_left _ (hle _ hm))

end GI.Splitting
