module

public import GIReduce.Bound.LogSquared.Boards.Kernel

@[expose] public section

/-!
# Numbering retained letters and measuring the maximum row width
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian.Heavy.Compute.Central GI.Faithful GI.Faithful.Rows GI.Height
open GI.Tables.Fixed GI.Simple
variable {B X I H : Type} [Group B] [Fintype X] [Group H]
    [DecidableEq X] [DecidableEq B] {F : I → Board B X}

variable (S : System F H) [DecidableEq I]
variable (i : I)

abbrev Row := {p : (F i).Mark // Keep S ⟨i,p⟩}

def elements : List (Row S i) :=
  (F i).points.filterMap fun p => if h : Keep S ⟨i,p⟩ then some ⟨p,h⟩ else none

theorem mem (p : Row S i) : p ∈ elements S i :=
  List.mem_filterMap.mpr ⟨p.val,(F i).covers p.val,dite_eq_left p.property⟩

def count := (elements S i).dedup.length

def index : Row S i ≃ Fin (count S i) := GI.Faithful.Rows.rank _ (mem S i)

def tuple : (Σ t, Fiber S ⟨i,t⟩) ≃ Row S i where
  toFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem size {d : ℕ} (hd : ∀ y : Slot F, EmbedsSym d (Atom y)) (main : GI.CFSG) :
    count S i ≤ span d * Nat.card (F i).Index := by
  have ht := Nat.card_congr ((tuple S i).trans (index S i))
  rw [Nat.card_fin,Nat.card_sigma] at ht
  rw [← ht,Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (fun a _ => bound S ⟨i,a⟩ hd main)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]

def width := (S.rows.map (count S)).foldr max 0

theorem fits : count S i ≤ width S := by
  have aux (n : ℕ) (s : List ℕ) (hs : n ∈ s) : n ≤ s.foldr max 0 := by
    induction s with
    | nil => contradiction
    | cons x l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hs with rfl|hn
      · exact le_max_left _ _
      exact (ih hn).trans (le_max_right _ _)
  exact aux _ _ (List.mem_map.mpr ⟨i,S.covers i,rfl⟩)

theorem width_le {b : ℕ} (hb : ∀ j, count S j ≤ b) : width S ≤ b := by
  suffices aux : ∀ l : List I, (l.map (count S)).foldr max 0 ≤ b from aux S.rows
  intro l
  induction l with
  | nil => exact Nat.zero_le _
  | cons j l ih => exact max_le (hb j) ih

end GI.LogSquared.Boards
end
