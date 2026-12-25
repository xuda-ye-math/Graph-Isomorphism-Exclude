module

public import GIReduce.LogSquared.Coordinates.MaskOrder

@[expose] public section

/-! # Exact lengths of the two fixed-weight branches -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Coordinates.Decompose.Effective
namespace Ranks
variable {X : Type} [DecidableEq X]

theorem within {xs : List X} {B : Finset X} (h : B ∈ masks xs) {x : X} (hx : x ∈ B) :
    x ∈ xs := by
  induction xs generalizing B with
  | nil => simp [masks] at h; simp [h] at hx
  | cons a xs ih =>
    rw [masks,List.mem_append] at h
    rcases h with h|h
    · exact List.mem_cons_of_mem _ (ih h hx)
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h
    exact List.mem_cons.mpr ((Finset.mem_insert.mp hx).imp_right (ih hD))

variable {x : X} {xs : List X}

theorem absent (h : x ∉ xs) (t : ℕ) {B : Finset X} (hb : B ∈ choose xs t) : x ∉ B :=
  fun hx => h (within (List.mem_filter.mp hb).1 hx)

theorem split (h : x ∉ xs) (t : ℕ) :
    choose (x :: xs) t = choose xs t ++
      if t = 0 then [] else (choose xs (t-1)).map (insert x) := by
  rw [choose,masks,List.filter_append,List.filter_map]
  congr 1
  have card : ∀ B ∈ masks xs, (insert x B).card = B.card + 1 :=
    fun _ hb => Finset.card_insert_of_notMem (fun hx => h (within hb hx))
  cases t with
  | zero =>
    rw [ite_eq_left rfl,List.map_eq_nil_iff,List.filter_eq_nil_iff]
    intro B hb
    simp [card B hb]
  | succ t =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,choose]
    apply congrArg (List.map (insert x))
    apply List.filter_congr
    intro B hb
    simp [card B hb]

theorem length (h : xs.Nodup) (t : ℕ) : (choose xs t).length = xs.length.choose t := by
  induction xs generalizing t with
  | nil => cases t <;> simp [choose,masks]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    rw [split hx,List.length_append,ih ht,List.length_cons]
    cases t with
    | zero => simp
    | succ t => simp [ih ht,Nat.choose_succ_succ,Nat.add_comm]

end Ranks

end GI.LogSquared.Coordinates.Native
end
