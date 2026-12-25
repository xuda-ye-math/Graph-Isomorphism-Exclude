module

public import GITheory.LogSquared.Models.Candidates

@[expose] public section

/-!
# Counts for the table search before testing group laws
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

theorem batch_size {A B : Type} (u : List A) (f : A → List B) {n : ℕ}
    (h : ∀ a ∈ u, (f a).length ≤ n) : (u.flatMap f).length ≤ u.length*n := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add (ih (fun a ha => h a (List.mem_cons_of_mem _ ha))) (h x (by simp))

omit [Group T] in
theorem heads_size (u : List T) : (heads u).length ≤ 6 * (u.length+1)^5 := by
  unfold heads
  refine (batch_size _ _ (n := (u.length+1)^5) ?_).trans_eq (by rw [List.length_range])
  intro j hj
  rw [lists_size]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (List.mem_range.mp hj)))

variable [DecidableEq T]

theorem tails_size (u : List T) (t : T) :
    (tails u t).length ≤ (u.length+1) * u.length^64 := by
  unfold tails
  refine (batch_size _ _ (n := u.length^64) ?_).trans_eq (by rw [List.length_range])
  intro j _
  split
  · rw [lists_size]; assumption
  · exact Nat.zero_le _

def volume (n : ℕ) := n * (6 * (n+1)^5 * ((n+1)*n^64))

theorem candidates_size (u : List T) : (candidates u).length ≤ volume u.length := by
  apply batch_size
  intro t _
  refine (batch_size _ _ (n := (u.length+1) * u.length^64) ?_).trans
    (Nat.mul_le_mul_right _ (heads_size _))
  intro r _
  rw [List.length_map]
  exact tails_size u t

theorem paired_candidates [Finite T] {U : Type} [Group U] [DecidableEq U]
    (h : Seeded T) (e : T ≃* U) {u : List T} {v : List U}
    (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T)
    (hv : ∀ x, x ∈ v) (hvn : v.length = Nat.card U) :
    ∃ a ∈ candidates u, listGroup a = ⊤ ∧ a.map e ∈ candidates v := by
  obtain ⟨r,t,s,hs,hg⟩ := trim h
  exact ⟨_,hs.mem hu hun,hg,by rw [List.map_append]; exact (hs.map e).mem hv hvn⟩

end GI.LogSquared.Models

