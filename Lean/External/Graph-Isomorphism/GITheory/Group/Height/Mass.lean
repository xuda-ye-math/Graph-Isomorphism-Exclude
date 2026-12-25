module

public import GITheory.Group.Height.Extension
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Integer mass of a finite group

A simple factor contributes the binary logarithm of its order rounded
down. Alternating factors may instead use a linear budget. The constant
256 allows the elementary primitive bound 2^(97n) in degree n.
-/

noncomputable section

namespace GI.Height

universe u

def altCost (n : ℕ) := 256 * (n-1) - 3

def charges (T : Type u) [Group T] : Set ℕ :=
  {k | k = Nat.log 2 (Nat.card T) ∨
    ∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n)) ∧ k = altCost n}

def basic : Weight.{u} ℕ where
  get T := sInf (charges T)
  congr := by
    intro G H _ _ e
    apply congrArg sInf
    ext k
    unfold charges
    simp only [Set.mem_ofPred_eq,Nat.card_congr e.toEquiv]
    apply or_congr Iff.rfl
    apply exists_congr
    intro n
    apply and_congr Iff.rfl
    apply and_congr _ Iff.rfl
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩,fun ⟨f⟩ => ⟨e.trans f⟩⟩

def mass (G : Type u) [Group G] [Finite G] : ℕ := basic.total G

variable {G H T : Type u} [Group G] [Group H] [Group T]

theorem basic_log (T : Type u) [Group T] : basic.get T ≤ Nat.log 2 (Nat.card T) :=
  Nat.sInf_le (s := charges T) (Or.inl rfl)

theorem basic_alt {n : ℕ} (hn : 5 ≤ n) (e : T ≃* alternatingGroup (Fin n)) :
    basic.get T ≤ altCost n :=
  Nat.sInf_le (s := charges T) (Or.inr ⟨n,hn,⟨e⟩,rfl⟩)

theorem basic_cases (T : Type u) [Group T] :
    basic.get T = Nat.log 2 (Nat.card T) ∨
      ∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n)) ∧ basic.get T = altCost n :=
  Nat.sInf_mem (s := charges T) ⟨_,Or.inl rfl⟩

theorem basic_alt_eq {n : ℕ} (hn : 5 ≤ n) (e : T ≃* alternatingGroup (Fin n)) :
    basic.get T = min (Nat.log 2 (Nat.card T)) (altCost n) := by
  apply le_antisymm (le_min (basic_log T) (basic_alt hn e))
  rcases basic_cases T with he | ⟨m,hm,⟨f⟩,he⟩
  · exact (min_le_left _ _).trans he.ge
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have ht := congrArg (2 * ·) (Nat.card_congr (e.symm.trans f).toEquiv)
  rw [two_mul_nat_card_alternatingGroup,two_mul_nat_card_alternatingGroup,
    Nat.card_perm,Nat.card_perm,Nat.card_fin,Nat.card_fin] at ht
  have hnm : n ≤ m := not_lt.mp (mt (Nat.factorial_lt (by omega : 0 < m)).mpr ht.symm.not_lt)
  exact (min_le_right _ _).trans (by rw [he]; unfold altCost;omega)

namespace mass

variable [Finite G] [Finite H] [Finite T]

theorem congr (e : G ≃* H) : mass G = mass H := basic.total_congr e

theorem zero (G : Type u) [Group G] [Finite G] [Subsingleton G] : mass G = 0 :=
  basic.total_zero G

theorem simple (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] : mass G = basic.get G :=
  basic.total_simple G

theorem surjection (p : G →* H) (hp : Function.Surjective p) :
    mass G = mass p.ker + mass H := basic.surjection p hp

theorem kernel (p : G →* H) : mass G = mass p.ker + mass p.range :=
  basic.kernel p

theorem quotient (N : Subgroup G) [N.Normal] : mass G = mass N + mass (G ⧸ N) :=
  basic.quotient N

theorem subgroup (p : G →* H) (hp : Function.Injective p) : mass G = mass p.range :=
  basic.subgroup p hp

theorem prod : mass (G × H) = mass G + mass H := basic.prod

theorem two_pow (G : Type u) [Group G] [Finite G] : 2 ^ mass G ≤ Nat.card G := by
  have hh : basic.Tally G (mass G) := basic.tally G
  generalize mass G = a at hh ⊢
  revert ‹Finite G›
  induction hh with
  | nil => intro _; rw [pow_zero,Nat.card_unique]
  | @step G H T _ _ _ _ i p hi hp he b _ ih =>
    intro _
    have : Finite H := Finite.of_injective _ hi
    have : Finite T := Finite.of_surjective _ hp
    have hT := (Nat.pow_le_pow_right (by decide : 0 < 2) (basic_log T)).trans
      (Nat.pow_log_le_self 2 (Nat.card_pos (α := T)).ne')
    rw [pow_add,Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv,
      ← he,← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv,mul_comm]
    exact Nat.mul_le_mul hT ih

theorem le_log (G : Type u) [Group G] [Finite G] : mass G ≤ Nat.log 2 (Nat.card G) :=
  Nat.le_log_of_pow_le (by decide) (two_pow G)

theorem pos (G : Type u) [Group G] [Finite G] [Nontrivial G] : 0 < mass G := by
  obtain ⟨N,_,_⟩ := exists_simple_quotient G
  rw [quotient N,simple (G ⧸ N)]
  apply Nat.add_pos_right
  rcases basic_cases (G ⧸ N) with h|⟨n,hn,_,h⟩
  · rw [h]
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using
      (show 2 ≤ Nat.card (G ⧸ N) from Finite.one_lt_card))
  rw [h]
  unfold altCost
  omega

end mass
end GI.Height
