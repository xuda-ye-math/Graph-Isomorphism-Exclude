module

public import GITheory.Algebra.Finite.FixedQuotient

@[expose] public section

/-! # Exhaustion by successive fixed-vector spaces -/

noncomputable section
namespace GIE.Scalars

open GI GI.FiniteAlgebra Equiv
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable {p b : ℕ} [Fact p.Prime]

variable (a : LinearRight K G V)

def prior (U : Submodule K V) : Submodule K V where
  carrier := {v | ∀ g, a.act g v - v ∈ U}
  zero_mem' := fun g => by simp
  add_mem' := by
    intro x y hx hy g
    rw [map_add,add_sub_add_comm]
    exact U.add_mem (hx g) (hy g)
  smul_mem' := by
    intro r x hx g
    rw [map_smul,← smul_sub]
    exact U.smul_mem r (hx g)

def level : ℕ → Submodule K V
  | 0 => ⊥
  | i+1 => prior a (level i)

theorem level_iff {n : ℕ} {x : V} : x ∈ level a (n+1) ↔ ∀ g, a.act g x - x ∈ level a n :=
  Iff.rfl

theorem growing (n : ℕ) : level a n ≤ level a (n+1) := by
  induction n with
  | zero => exact bot_le
  | succ i ih => exact fun _ h g => ih ((level_iff a).mp h g)

theorem stable_mem {n : ℕ} {x : V} (h : x ∈ level a n) (g : G) :
    a.act g x ∈ level a n := by
  have e := (level_iff a).mp (growing a n h) g
  simpa only [sub_add_cancel] using (level a n).add_mem e h

theorem stable (n : ℕ) : a.Stable (level a n) := by
  intro g
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact stable_mem a hx _
  · intro x hx
    exact ⟨_,stable_mem a hx g⁻¹,by rw [← a.act_mul,inv_mul_cancel,a.act_one]⟩

theorem exhaust [Finite K] [FiniteDimensional K V] (primary : IsPGroup p G)
    (div : p ∣ Nat.card K) : ∃ n, level a n = ⊤ := by
  by_contra! h
  have inc (n : ℕ) : level a n < level a (n+1) := by
    obtain ⟨x,hx,u⟩ := a.exists_fixed_mod (level a n) (stable a n) primary div (h n)
    exact lt_of_le_not_ge (growing a n) fun l => hx (l u)
  have d (n : ℕ) : n ≤ Module.finrank K (level a n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (Submodule.finrank_lt_finrank_of_lt (inc i)))
  exact Nat.not_succ_le_self _ ((d (Module.finrank K V+1)).trans (Submodule.finrank_le _))

end GIE.Scalars
