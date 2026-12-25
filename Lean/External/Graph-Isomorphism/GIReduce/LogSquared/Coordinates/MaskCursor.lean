module

public import GIReduce.LogSquared.Coordinates.MaskSplit

@[expose] public section

/-! # Unrank one digit while retaining only three decreasing counters -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Coordinates.Decompose.Effective
namespace Ranks
variable {X : Type} [DecidableEq X]

structure Cursor where
  left : ℕ
  need : ℕ
  rank : ℕ

namespace Cursor
variable (s : Cursor)
def zeros := (s.left - 1).choose s.need
def hit := s.zeros ≤ s.rank
def advance : Cursor :=
  if s.zeros ≤ s.rank then ⟨s.left-1,s.need-1,s.rank-s.zeros⟩
  else ⟨s.left-1,s.need,s.rank⟩

def Valid (xs : List X) (B : Finset X) :=
  s.left = xs.length ∧ (choose xs s.need)[s.rank]? = some B

theorem next {x : X} {xs : List X} {B : Finset X}
    (hn : (x :: xs).Nodup) (h : s.Valid (x :: xs) B) :
    (s.hit ↔ x ∈ B) ∧ s.advance.Valid xs (B.erase x) := by
  obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
  obtain ⟨hl,hb⟩ := h
  have hs : s.left - 1 = xs.length := by rw [hl,List.length_cons,Nat.add_sub_cancel]
  have hz : (choose xs s.need).length = s.zeros := by rw [length ht,zeros,hs]
  rw [Ranks.split hx] at hb
  by_cases hp : s.zeros ≤ s.rank
  · rw [List.getElem?_append_right (hz.trans_le hp),hz] at hb
    have hk : s.need ≠ 0 := by
      intro he
      rw [ite_eq_left he] at hb
      simp at hb
    rw [ite_eq_right hk,List.getElem?_map] at hb
    obtain ⟨D,hD,rfl⟩ := Option.map_eq_some_iff.mp hb
    have hxD := absent hx _ (List.mem_of_getElem? hD)
    rw [advance,ite_eq_left hp,Finset.erase_insert hxD]
    exact ⟨iff_of_true hp (Finset.mem_insert_self _ _),hs,hD⟩
  · rw [List.getElem?_append_left ((Nat.lt_of_not_ge hp).trans_eq hz.symm)] at hb
    have hxB := absent hx _ (List.mem_of_getElem? hb)
    rw [advance,ite_eq_right hp,Finset.erase_eq_of_notMem hxB]
    exact ⟨iff_of_false hp hxB,hs,hb⟩

end Cursor

end Ranks

end GI.LogSquared.Coordinates.Native
end
