module

public import GIE.WL.Sorted

@[expose] public section

/-! # Changing the alphabet without changing the order of signatures -/

noncomputable section
namespace GIE.WL

open GIE.Closure

variable {β γ V I : Type} [LinearOrder β] [LinearOrder γ]

theorem tied {a b : β} {u v : γ} (f : a < b ↔ u < v) (g : b < a ↔ v < u) :
    a = b ↔ u = v := by
  simp only [le_antisymm_iff,← not_lt,f,g]

variable [Fintype V]

/-- A first differing value occurs in the smaller row. This allows
comparison even when the alphabets have gaps or different codomains. -/
theorem pivot (f : I → V → β) (x y : I) : rows (f x) < rows (f y) ↔
    ∃ z, (rows (f y)).count (f x z) < (rows (f x)).count (f x z) ∧
      ∀ i w, f i w < f x z → (rows (f x)).count (f i w) = (rows (f y)).count (f i w) := by
  rw [rows_iff]
  constructor
  · rintro ⟨b,h,p⟩
    obtain ⟨z,rfl⟩ := occurs _ _ (Nat.zero_le _ |>.trans_lt h)
    exact ⟨z,h,fun i w => p (f i w)⟩
  · rintro ⟨z,h,p⟩
    refine ⟨_,h,fun b l => ?_⟩
    by_cases e : ∃ i w, f i w = b
    · obtain ⟨i,w,rfl⟩ := e
      exact p i w l
    have zero (i) : (rows (f i)).count b = 0 := Nat.eq_zero_of_not_pos
      (fun a => e ⟨i,occurs _ _ a⟩)
    rw [zero,zero]

theorem change_rows {f : I → V → β} {g : I → V → γ}
    (q : ∀ i j x y, f i x < f j y ↔ g i x < g j y) (x y : I) :
    rows (f x) < rows (f y) ↔ rows (g x) < rows (g y) := by
  have e (i j z) : (rows (f i)).count (f j z) = (rows (g i)).count (g j z) := by
    rw [count_rows,count_rows]
    exact congrArg amount (funext fun w => propext (tied (q i j w z) (q j i z w)))
  simp only [pivot f,pivot g,q,e]

end GIE.WL
