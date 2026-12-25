module

public import GITheory.LogSquared.Classical.DistinctLines

@[expose] public section

/-! # Keep precisely the last index of each projective line -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical.Twist.Data GI.LogSquared.Classical.Natural Module

namespace LastLine

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [DecidableEq V]
    (fs : List (Dual E V)) (s : List V)

def later (i : Fin s.length) :=
  (s.drop (i.val+1)).any (equalLine fs (s.get i))

theorem later_iff (i : Fin s.length) : later fs s i = true ↔
    ∃ j : Fin s.length, i.val + 1 ≤ j.val ∧ equalLine fs (s.get i) (s.get j) = true := by
  rw [later,List.any_eq_true]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_drop_iff_getElem.mp hy
    exact ⟨⟨i.val+1+k,by omega⟩,by simp,h⟩
  · rintro ⟨j,hj,h⟩
    refine ⟨s.get j,List.mem_drop_iff_getElem.mpr ⟨j.val-(i.val+1),by omega,?_⟩,h⟩
    simp [Nat.add_sub_of_le hj,List.get_eq_getElem]

def keep (i : Fin s.length) := !(later fs s i)

theorem filtered :
    ((List.finRange s.length).filter (keep fs s)).map s.get = uniqueLines fs s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change ((List.finRange (s.length+1)).filter (keep fs (x :: s))).map (x :: s).get = _
    rw [List.finRange_succ,List.filter_cons,List.filter_map]
    have e : keep fs (x :: s) ∘ Fin.succ = keep fs s := by
      funext i
      rfl
    have h : keep fs (x :: s) (0 : Fin (s.length+1)) = !(s.any (equalLine fs x)) := rfl
    rw [e,h,uniqueLines,← ih]
    cases s.any (equalLine fs x) <;> simp only [Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_map] <;> rfl

end LastLine

end GI.LogSquared.Coordinates.Native
end
