module

public import GITheory.Group.Height.Outer.Orthogonal.Basic

@[expose] public section

/-!
# A quadratic identity on the nonzero scalars

Three distinct nonzero evaluations determine every coefficient. The
argument uses divided differences and works in characteristic two.
-/

namespace GI.Height.OuterBudget.Quad.Cone

variable {F : Type*} [Field F] [Finite F]

theorem nonzero_scalars (h : 3 < Nat.card F) :
    ∃ a b : F, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ b ≠ a := by
  have hs : ¬ (Set.univ : Set F) ⊆ {0,1} := by
    intro he
    have ht := (Set.ncard_le_ncard he).trans (Set.ncard_insert_le _ _)
    rw [Set.ncard_univ,Set.ncard_singleton] at ht
    omega
  obtain ⟨a,_,ha⟩ := Set.not_subset.mp hs
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ha
  have ht : ¬ (Set.univ : Set F) ⊆ {0,1,a} := by
    intro he
    have h₁ := (Set.ncard_le_ncard he).trans (Set.ncard_insert_le _ _)
    have h₂ := Set.ncard_insert_le (1 : F) {a}
    rw [Set.ncard_univ] at h₁
    rw [Set.ncard_singleton] at h₂
    omega
  obtain ⟨b,_,hb⟩ := Set.not_subset.mp ht
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hb
  exact ⟨a,b,ha.1,ha.2,hb⟩

theorem roots (hf : 3 < Nat.card F) {u v w : F}
    (h : ∀ t : F, t ≠ 0 → u * t^2 + v * t + w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hs (x : F) (hx : x ≠ 0) (hx' : x ≠ 1) : (x + 1) * u + v = 0 := by
    apply (mul_eq_zero.mp (show (x - 1) * ((x + 1) * u + v) = 0 by
      linear_combination h x hx - h 1 one_ne_zero)).resolve_left (sub_ne_zero.mpr hx')
  obtain ⟨a,b,ha,ha',hb,hb',hne⟩ := nonzero_scalars hf
  have hu : u = 0 := (mul_eq_zero.mp (show (b-a) * u = 0 by
    linear_combination hs b hb hb' - hs a ha ha')).resolve_left (sub_ne_zero.mpr hne)
  have hv : v = 0 := by simpa [hu] using hs a ha ha'
  exact ⟨hu,hv,by simpa [hu,hv] using h 1 one_ne_zero⟩

end GI.Height.OuterBudget.Quad.Cone
