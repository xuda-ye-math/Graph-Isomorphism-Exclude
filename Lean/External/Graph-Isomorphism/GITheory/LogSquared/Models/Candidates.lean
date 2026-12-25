module

public import GITheory.LogSquared.Models.Shape
public import GITheory.LogSquared.Classical.Tuples

@[expose] public section

/-!
# Listing the candidate generating tuples from table operations
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical.Twist.Data

def lists (u : List T) (n : ℕ) : List (List T) :=
  (tuples u n).map List.ofFn

omit [Group T] in
theorem lists_size (u : List T) (n : ℕ) : (lists u n).length = u.length ^ n := by
  rw [lists, List.length_map, tuples_size]

omit [Group T] in
theorem lists_mem {r u : List T} (h : r ⊆ u) : r ∈ lists u r.length := by
  apply List.mem_map.mpr
  refine ⟨r.get, ?_, List.ofFn_get r⟩
  suffices ∀ (n : ℕ) (a : Fin n → T), (∀ i, a i ∈ u) → a ∈ tuples u n from
    this _ _ (fun i => h (List.get_mem r i))
  intro n
  induction n with
  | zero => exact fun a _ => List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ n ih =>
    intro a ha
    rw [tuples]
    refine List.mem_flatMap.mpr ⟨a 0, ha _, List.mem_map.mpr
      ⟨fun i => a i.succ, ih _ (fun i => ha i.succ), ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

variable [DecidableEq T]

def conjugates (u : List T) (t : T) := (u.map (fun x => x*t*x⁻¹)).dedup

theorem mem_conjugates {u : List T} (hu : ∀ x, x ∈ u) (t x : T) :
    x ∈ conjugates u t ↔ x ∈ conjugatesOf t := by
  rw [conjugates, List.mem_dedup, List.mem_map]
  change _ ↔ IsConj t x
  simp only [hu, true_and, isConj_iff]

theorem conjugates_size {u : List T} (hu : ∀ x, x ∈ u) (t : T) :
    (conjugates u t).length = (conjugatesOf t).ncard := by
  have he : (↑(conjugates u t).toFinset : Set T) = conjugatesOf t := by
    ext x
    exact List.mem_toFinset.trans (mem_conjugates hu t x)
  rw [← he, Set.ncard_coe_finset, conjugates, List.toFinset_card_of_nodup (List.nodup_dedup _)]

def tails (u : List T) (t : T) : List (List T) :=
  let c := conjugates u t
  (List.range (u.length+1)).flatMap fun j =>
    if c.length ^ j ≤ u.length ^ 64 then lists c j else []

def heads (u : List T) : List (List T) := (List.range 6).flatMap (lists u)

def candidates (u : List T) : List (List T) :=
  u.flatMap fun t => (heads u).flatMap fun r => (tails u t).map (r ++ ·)

theorem Shape.mem {r s u : List T} {t : T} (h : Shape r t s)
    (hu : ∀ x, x ∈ u) (hn : u.length = Nat.card T) : r ++ s ∈ candidates u := by
  refine List.mem_flatMap.mpr ⟨t,hu _,List.mem_flatMap.mpr ⟨r,?_,List.mem_map.mpr ⟨s,?_,rfl⟩⟩⟩
  · exact List.mem_flatMap.mpr ⟨r.length,List.mem_range.mpr (Nat.lt_succ_of_le h.head),lists_mem (fun _ _ => hu _)⟩
  · refine List.mem_flatMap.mpr ⟨s.length,List.mem_range.mpr (by rw [hn]; exact Nat.lt_succ_of_le h.tail),?_⟩
    have hv : (conjugates u t).length ^ s.length ≤ u.length ^ 64 := by
      rw [conjugates_size hu,hn]
      exact h.volume
    rw [ite_eq_left hv]
    exact lists_mem (fun x hx => (mem_conjugates hu _ _).mpr (h.inside x hx))

end GI.LogSquared.Models

