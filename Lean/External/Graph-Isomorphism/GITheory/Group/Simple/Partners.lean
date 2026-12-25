module

public import GITheory.Group.Simple.Index

@[expose] public section

/-!
# Widths of diagonals and the minimum subgroup index

If a full coordinate has no partner then every element supported on
that coordinate lifts. Excluding this case gives the two bounds on
the order of an arbitrary subgroup of a power of a simple group.
-/

namespace GI.Simple

variable {G T ι : Type*} [Group G] [Group T]

noncomputable def minIndex (T : Type*) [Group T] :=
  sInf {n : ℕ | ∃ K : Subgroup T, K ≠ ⊤ ∧ K.index = n}

theorem minIndex_le (K : Subgroup T) (hk : K ≠ ⊤) : minIndex T ≤ K.index :=
  Nat.sInf_le ⟨K, hk, rfl⟩

theorem minIndex_le_card [Nontrivial T] : minIndex T ≤ Nat.card T := by
  simpa using minIndex_le (⊥ : Subgroup T) bot_ne_top

theorem two_le_minIndex [Nontrivial T] [Finite T] : 2 ≤ minIndex T := by
  have hn : {n : ℕ | ∃ K : Subgroup T, K ≠ ⊤ ∧ K.index = n}.Nonempty :=
    ⟨_, ⊥, bot_ne_top, rfl⟩
  obtain ⟨K, hk, heq⟩ := Nat.sInf_mem hn
  unfold minIndex
  rw [← heq]
  have h0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h1 : K.index ≠ 1 := mt Subgroup.index_eq_one.mp hk
  omega

theorem four_le_card [Nontrivial T] [Group.IsPerfect T] [Finite T] : 4 ≤ Nat.card T := by
  by_contra! h
  have h2 : 1 < Nat.card T := Finite.one_lt_card
  have : Fact (Nat.Prime (Nat.card T)) := ⟨by
    rcases (show Nat.card T = 2 ∨ Nat.card T = 3 by omega) with h' | h'
    · rw [h']; exact Nat.prime_two
    · rw [h']; exact Nat.prime_three⟩
  have : IsCyclic T := isCyclic_of_prime_card rfl
  have := IsCyclic.isMulCommutative (α := T)
  exact Group.IsPerfect.not_isSolvable T (Group.isSolvable_of_comm mul_comm')

theorem range_bound [Finite T] (p : G →* T) (hp : ¬ Function.Surjective p) :
    Nat.card p.range * minIndex T ≤ Nat.card T :=
  (Nat.mul_le_mul_left _ (minIndex_le _ (mt MonoidHom.range_eq_top.mp hp))).trans
    p.range.card_mul_index.le

variable [IsSimpleGroup T] [Group.IsPerfect T] [Finite T]

/-- A singleton diagonal is a complete coordinate subgroup. -/
theorem lift_singleton [Finite ι] (p : ι → G →* T) (i : ι)
    (hi : Function.Surjective (p i))
    (hne : ∀ j, j ≠ i → (p j).ker ≠ (p i).ker) (z : T) :
    ∃ x, p i x = z ∧ ∀ j, j ≠ i → p j x = 1 := by
  let s := {j | j ≠ i}
  have hm (j : ι) (hj : j ∈ s) : (p j).ker.map (p i) = ⊤ := by
    by_cases hf : Function.Surjective (p j)
    · exact map_ker_eq_top _ hi _ (mt (kernel_le_iff_eq (p j) hf (p i) hi).mp (hne j hj))
    · exact map_ker_of_proper _ hi _ hf
  have hall := normal_images (p i) hi (fun j => (p j).ker) s (Set.toFinite s)
    (fun j _ => (p j).normal_ker) hm
  have hz : z ∈ (⨅ j ∈ s, (p j).ker).map (p i) := hall.symm ▸ Subgroup.mem_top z
  obtain ⟨x, hx, heq⟩ := Subgroup.mem_map.mp hz
  exact ⟨x, heq, fun j hj => Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx j) hj⟩

theorem partners_of_missing [Fintype ι] (p : ι → G →* T)
    (hmiss : ∀ i, ∃ z, ¬ ∃ x, p i x = z ∧ ∀ j, j ≠ i → p j x = 1) :
    Partners p Finset.univ := by
  intro i _ hi
  obtain ⟨z, hz⟩ := hmiss i
  by_contra! h
  exact hz (lift_singleton p i hi (fun j hj => h j (Finset.mem_univ _) hj) z)

theorem order_bounds [Finite G] [Fintype ι] (p : ι → G →* T)
    (hp : Partners p Finset.univ) (hsep : ∀ x, (∀ i, p i x = 1) → x = 1) :
    Nat.card G * 2 ^ Nat.card ι ≤ Nat.card T ^ Nat.card ι ∧
    Nat.card G ^ 2 * minIndex T ^ Nat.card ι ≤ (Nat.card T ^ Nat.card ι) ^ 2 := by
  have hk : jointKernel p Finset.univ = ⊥ := by
    apply bot_unique
    intro x hx
    exact Subgroup.mem_bot.mpr (hsep x (fun i =>
      (mem_jointKernel p _ x).mp hx i (Finset.mem_univ _)))
  have ht := four_le_card (T := T)
  have hμ := minIndex_le_card (T := T)
  have hc : Nat.card T ≤ Nat.card T ^ 2 := by
    simpa using Nat.pow_le_pow_right (Nat.card_pos (α := T)) (show 1 ≤ 2 by decide)
  constructor
  · have h := count_coordinates p _ hp 2 (Nat.card T) 1 (by omega)
      (fun i hi => by
        rw [pow_one]
        exact (Nat.mul_le_mul_left _ two_le_minIndex).trans (range_bound (p i) hi))
      (fun i _ => by
        rw [pow_one, pow_two (Nat.card T)]
        exact Nat.mul_le_mul (p i).range.card_le_card_group ht)
    simpa [hk, Nat.card_eq_fintype_card (α := ι)] using h
  · have h := count_coordinates p _ hp (minIndex T) (Nat.card T ^ 2) 2 (hμ.trans hc)
      (fun i hi => by
        rw [pow_two, pow_two, mul_assoc]
        exact Nat.mul_le_mul (p i).range.card_le_card_group (range_bound (p i) hi))
      (fun i _ => by
        rw [pow_two (Nat.card T ^ 2)]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (p i).range.card_le_card_group 2)
          (Nat.pow_le_pow_left hμ 2))
    rw [← pow_mul, Nat.mul_comm (Nat.card ι), pow_mul]
    simpa [hk, Nat.card_eq_fintype_card (α := ι)] using h

end GI.Simple
