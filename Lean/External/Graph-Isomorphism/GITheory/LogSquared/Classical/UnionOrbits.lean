module

public import GITheory.LogSquared.Classical.DistinctLines

@[expose] public section

/-!
# Closing a list of seed lines under the given generators
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

open Sift

variable {J : Type*} [Group J] [DecidableEq V] (Q : ProjectiveRight E J V)
    (forms : List (Dual E V)) (s : List J) (b : ℕ)

def joined (xs : List V) :=
  xs.flatMap fun x => readLines Q x (search Q forms x s b)

def output (xs : List V) := uniqueLines forms (joined Q forms s b xs)

variable {forms s b} {xs : List V}
    (hf : Spans E forms) (hs : listGroup s = ⊤)
    (hx : ∀ x ∈ xs, x ≠ 0 ∧ Covered (Q.subspaces.act (E ∙ x)) b)

include hf hx in
theorem joined_length : (joined Q forms s b xs).length ≤ xs.length * b := by
  classical
  induction xs with
  | nil => simp [joined]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hx
    have w := width _ _ hx.1.2 (stages_nodup Q.subspaces (E ∙ x) s b)
    rw [joined,List.flatMap_cons,List.length_append,readLines,List.length_map,
      search_eq Q hf hx.1.1,List.length_cons,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add (ih hx.2) w

include hx in
theorem joined_ne (forms : List (Dual E V)) (s : List J) :
    ∀ y ∈ joined Q forms s b xs, y ≠ 0 := by
  intro y hy
  obtain ⟨x,hx',h⟩ := List.mem_flatMap.mp hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact fun e => (hx x hx').1 ((Q.act j).injective (e.trans (map_zero _).symm))

include hf hx hs in
theorem output_iff (L : Submodule E V) :
    L ∈ project E (output Q forms s b xs) ↔
      ∃ x ∈ xs, ∃ j : J, Q.subspaces.act (E ∙ x) j = L := by
  classical
  rw [output,unique_project hf _ (joined_ne Q hx _ _),List.mem_dedup,project,List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx',h⟩ := List.mem_flatMap.mp hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact ⟨x,hx',j,line_move Q _ _⟩
  rintro ⟨x,hx',j,rfl⟩
  obtain ⟨hn,hc⟩ := hx x hx'
  obtain ⟨r,hr,he⟩ := bounded_complete _ _ s hc (g := j) (by rw [hs]; exact Subgroup.mem_top j)
  change r ∈ lineReps Q x s b at hr
  rw [← search_eq Q hf hn s b] at hr
  exact ⟨Q.act r x,List.mem_flatMap.mpr ⟨x,hx',List.mem_map_of_mem hr⟩,
    (line_move Q x r).symm.trans he⟩

end GI.LogSquared.Classical.Twist.Data
