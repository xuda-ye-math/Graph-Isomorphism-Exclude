module

public import GITheory.Auxiliary.SingleExponential.Components.Covering.Index

@[expose] public section

/-!
# The first matching index above a target

The indices need not be monotone. Only the predecessor of the first
successful prefix is used in the bound. There is a separate estimate
allowing the empty letter domain.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Covering

variable {G : Type*} [Group G] {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (K : Subgroup G)

def initial (s t : ℕ) : Set (Fin s) := {x | x.val < t}

theorem initial_empty : initial s 0 = ∅ := by ext; simp [initial]

theorem initial_univ : initial s s = Set.univ := by ext; simp [initial]

theorem initial_step (x : Fin s) :
    initial s (x.val+1) = insert x (initial s x.val) := by
  ext y
  simp only [initial,Set.mem_ofPred_eq,Set.mem_insert_iff,Fin.ext_iff]
  omega

abbrev level (t : ℕ) := gate π K (initial s t)

variable (hi : Function.Injective π) {R : ℕ} (hr : R ≤ K.index)

include hi hr in
theorem eventually_reaches : ∃ t, R ≤ (level π K t).index :=
  ⟨s,by rw [level,initial_univ,gate_univ π K hi]; exact hr⟩

open scoped Classical

def crossing := Nat.find (eventually_reaches π K hi hr)

theorem crossing_le : crossing π K hi hr ≤ s := by
  apply Nat.find_min'
  rw [level,initial_univ,gate_univ π K hi]
  exact hr

def position : Fin (s+1) := ⟨crossing π K hi hr,Nat.lt_succ_of_le (crossing_le π K hi hr)⟩

abbrev chosen := level π K (crossing π K hi hr)

theorem reaches : R ≤ (chosen π K hi hr).index :=
  Nat.find_spec (eventually_reaches π K hi hr)

theorem before {t : ℕ} (ht : t < crossing π K hi hr) :
    (level π K t).index < R :=
  lt_of_not_ge (Nat.find_min (eventually_reaches π K hi hr) ht)

theorem width (hR : 1 ≤ R) :
    (chosen π K hi hr).index ≤ max 1 (s ^ 2) * R := by
  let := Finite.of_injective π hi
  unfold chosen
  have h := crossing_le π K hi hr
  generalize e : crossing π K hi hr = n at *
  cases n with
  | zero =>
    rw [level,initial_empty,gate_empty,Subgroup.index_top]
    exact hR.trans (Nat.le_mul_of_pos_left R (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
  | succ t =>
    let x : Fin s := ⟨t,h⟩
    have a := before π K hi hr (t := t) (by omega)
    have b := index_next π K (initial s t) x
    rw [Fintype.card_fin] at b
    rw [level,initial_step x]
    exact b.trans (Nat.mul_le_mul (le_max_right _ _) a.le)

theorem width_pos (hR : 1 ≤ R) (hs : 1 ≤ s) :
    (chosen π K hi hr).index ≤ s^2 * R := by
  simpa only [max_eq_right (one_le_pow₀ hs)] using width π K hi hr hR

theorem mass : K.relIndex (chosen π K hi hr) * (chosen π K hi hr).index ≤ 2 ^ s * K.index := by
  simpa only [Fintype.card_fin] using overlap π K (initial s (crossing π K hi hr))

end GI.Auxiliary.SingleExponential.Components.Covering
