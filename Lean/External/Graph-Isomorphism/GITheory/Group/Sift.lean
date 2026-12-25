module

public import GITheory.Group.Cover
public import Mathlib.Data.Finite.Perm

@[expose] public section

/-!
# Generator compression

Scan the list from right to left. Keep a letter precisely when the subgroup
grows. Each retained letter at least doubles the order, so the final list
has at most the square of the faithful permutation degree many entries.
The computational version takes a membership test as a parameter.
-/

namespace GI

variable {A : Type*} [Group A]

theorem listGroup_cons_le (x : A) (s : List A) (K : Subgroup A) :
    listGroup (x :: s) ≤ K ↔ x ∈ K ∧ listGroup s ≤ K := by
  unfold listGroup
  rw [Subgroup.closure_le, Subgroup.closure_le]
  constructor
  · intro h
    exact ⟨h List.mem_cons_self, fun _ hy => h (List.mem_cons_of_mem _ hy)⟩
  · rintro ⟨hx, hs⟩ y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hs hy

theorem listGroup_cons_eq (x : A) (s : List A) (hx : x ∈ listGroup s) :
    listGroup (x :: s) = listGroup s :=
  le_antisymm ((listGroup_cons_le _ _ _).mpr ⟨hx, le_rfl⟩)
    ((listGroup_cons_le _ _ _).mp le_rfl).2

theorem listGroup_cons_congr (x : A) {s t : List A} (h : listGroup s = listGroup t) :
    listGroup (x :: s) = listGroup (x :: t) := by
  have he (K : Subgroup A) : listGroup (x :: s) ≤ K ↔ listGroup (x :: t) ≤ K := by
    rw [listGroup_cons_le, listGroup_cons_le, h]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem subgroup_doubles {K L : Subgroup A} [Finite L] (h : K < L) :
    2 * Nat.card K ≤ Nat.card L := by
  by_contra! hlt
  exact (Subgroup.card_lt_of_lt h).ne'
    (Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' (Subgroup.card_dvd_of_le h.le) hlt)

theorem listGroup_cons_doubles [Finite A] (x : A) (s : List A) (hx : x ∉ listGroup s) :
    2 * Nat.card (listGroup s) ≤ Nat.card (listGroup (x :: s)) := by
  apply subgroup_doubles
  exact lt_of_le_not_ge ((listGroup_cons_le _ _ _).mp le_rfl).2
    (fun h => hx ((listGroup_cons_le _ _ _).mp h).1)

/-- One test per input item. The argument for the test contains only
generators retained in previous steps. -/
def compressWith {A : Type*} (member : List A → A → Bool) : List A → List A
  | [] => []
  | x :: s =>
    let t := compressWith member s
    if member t x then t else x :: t

omit [Group A] in
theorem compressWith_sublist (member : List A → A → Bool) (s : List A) :
    (compressWith member s).Sublist s := by
  induction s with
  | nil => exact .slnil
  | cons x s ih =>
    simp only [compressWith]
    split
    · exact .cons x ih
    · exact .cons_cons x ih

/-- Correctness hypothesis on an implementation of membership. -/
def MembershipSpec (member : List A → A → Bool) : Prop :=
  ∀ s x, member s x = true ↔ x ∈ listGroup s

theorem listGroup_compressWith {member : List A → A → Bool} (ok : MembershipSpec member)
    (s : List A) : listGroup (compressWith member s) = listGroup s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [compressWith]
    split
    · rename_i hx
      exact (listGroup_cons_eq x _ ((ok _ _).mp hx)).symm.trans (listGroup_cons_congr x ih)
    · exact listGroup_cons_congr x ih

theorem compressWith_order [Finite A] {member : List A → A → Bool}
    (ok : MembershipSpec member) (s : List A) :
    2 ^ (compressWith member s).length ≤ Nat.card (listGroup (compressWith member s)) := by
  induction s with
  | nil => exact Nat.card_pos
  | cons x s ih =>
    simp only [compressWith]
    split
    · exact ih
    · rename_i hx
      rw [List.length_cons, pow_succ']
      exact (Nat.mul_le_mul_left _ ih).trans (listGroup_cons_doubles x _ (mt (ok _ _).mpr hx))

/-- The faithful domain may be empty. No logarithms or field operations
are needed for the quadratic bound. -/
theorem compressWith_length [Finite A] {P : Type*} [Finite P]
    (φ : A →* Equiv.Perm P) (hφ : Function.Injective φ)
    {member : List A → A → Bool} (ok : MembershipSpec member) (s : List A) :
    (compressWith member s).length ≤ Nat.card P * Nat.card P := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  calc
    _ ≤ Nat.card (listGroup (compressWith member s)) := compressWith_order ok s
    _ ≤ Nat.card A := Subgroup.card_le_card_group _
    _ ≤ Nat.card (Equiv.Perm P) := Nat.card_le_card_of_injective φ hφ
    _ = (Nat.card P).factorial := Nat.card_perm
    _ ≤ Nat.card P ^ Nat.card P := Nat.factorial_le_pow _
    _ ≤ (2 ^ Nat.card P) ^ Nat.card P := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := (pow_mul ..).symm

/-- Mathematical choice of the membership predicate. Implementations use
`compressWith` and the preceding correctness and size theorems. -/
noncomputable def groupMember (s : List A) (x : A) : Bool := by
  classical
  exact decide (x ∈ listGroup s)

theorem groupMember_spec : MembershipSpec (groupMember (A := A)) := by
  intro s x
  simp [groupMember]

noncomputable def compressGenerators (s : List A) : List A :=
  compressWith groupMember s

theorem listGroup_compressGenerators (s : List A) :
    listGroup (compressGenerators s) = listGroup s :=
  listGroup_compressWith groupMember_spec s

theorem compressGenerators_length [Finite A] {P : Type*} [Finite P]
    (φ : A →* Equiv.Perm P) (hφ : Function.Injective φ) (s : List A) :
    (compressGenerators s).length ≤ Nat.card P * Nat.card P :=
  compressWith_length φ hφ groupMember_spec s

end GI
