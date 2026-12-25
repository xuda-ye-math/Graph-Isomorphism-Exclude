module

public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# Greedy subgroup search in a listed group

For a property closed under passage to subgroups, a rejected extension
can never be accepted later. A single scan suffices. Singleton extensions
give maximal p-subgroups and conjugacy classes give maximal proper
normal subgroups.
-/

namespace GI.Position.Batches.Selection.Scan

variable {G : Type*} [Group G] (grow : G → List G) (test : List G → Bool)

def run : List G → List G → List G
  | [], s => s
  | x :: xs, s =>
    let t := grow x ++ s
    run xs (if test t then t else s)

theorem larger (xs s : List G) : listGroup s ≤ listGroup (run grow test xs s) := by
  induction xs generalizing s with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [run]
    apply le_trans _ (ih _)
    split
    · rw [listGroup_append]; exact le_sup_right
    · exact le_rfl

omit [Group G] in
theorem length (xs s : List G) (m : ℕ) (h : ∀ x, (grow x).length ≤ m) :
    (run grow test xs s).length ≤ xs.length * m + s.length := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    rw [run,List.length_cons,Nat.succ_mul]
    apply (ih _).trans
    split
    · rw [List.length_append]
      have := h x
      omega
    · omega

theorem invariant (Q : Subgroup G → Prop) (hq : ∀ x, Q (listGroup (grow x)))
    (hsup : ∀ A B, Q A → Q B → Q (A ⊔ B)) (xs s : List G) (hs : Q (listGroup s)) :
    Q (listGroup (run grow test xs s)) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    rw [run]
    apply ih
    split
    · rw [listGroup_append]
      exact hsup _ _ (hq x) hs
    · exact hs

variable (good : Subgroup G → Prop) (ht : ∀ s, test s ↔ good (listGroup s))
include ht

theorem sound (xs s : List G) (hs : good (listGroup s)) :
    good (listGroup (run grow test xs s)) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    rw [run]
    apply ih
    split
    · exact (ht _).mp ‹_›
    · exact hs

theorem maximal (mono : ∀ A B, A ≤ B → good B → good A)
    (hg : ∀ x, x ∈ listGroup (grow x))
    (B : Subgroup G) (hb : good B) (hB : ∀ x ∈ B, listGroup (grow x) ≤ B)
    (xs s : List G) (hle : listGroup (run grow test xs s) ≤ B) :
    ∀ x ∈ xs, x ∈ B → x ∈ listGroup (run grow test xs s) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons]
    constructor
    · intro hx
      have h : listGroup s ≤ B := (larger _ _ _ _).trans hle
      have ha : test (grow x ++ s) := (ht _).mpr
        (mono _ _ (by rw [listGroup_append]; exact sup_le (hB x hx) h) hb)
      simp only [run,ite_eq_left ha]
      apply larger grow test xs (grow x ++ s)
      rw [listGroup_append]
      exact (show listGroup (grow x) ≤ _ from le_sup_left) (hg x)
    · rw [run] at hle ⊢
      exact ih _ hle

end GI.Position.Batches.Selection.Scan
