module

public import GIE.WL.Relabel

@[expose] public section

/-! # Coding three ordered names as one histogram index -/

noncomputable section
namespace GIE.WL

variable {b a c u v x y z i : ℕ}

def pack (b x y z : ℕ) := z + b * (y + b * x)

private theorem block (h : a < b) (l : x < y) : a + b * x < b * y := by
  have e := Nat.mul_le_mul_left b l
  rw [Nat.mul_succ] at e
  omega

theorem pack_bound (h : x < b) (k : y < b) (l : z < b) : pack b x y z < b * (b * b) :=
  block l (block k h)

theorem decode (hy : y < b) (hz : z < b) :
    pack b x y z = i ↔ x = i / (b * b) ∧ y = (i / b) % b ∧ z = i % b := by
  have pos := Nat.zero_le _ |>.trans_lt hy
  unfold pack
  rw [← Nat.div_div_eq_div_mul]
  constructor
  · intro h
    obtain ⟨d,e⟩ := (Nat.div_mod_unique pos).mpr ⟨h,hz⟩
    obtain ⟨f,g⟩ := (Nat.div_mod_unique pos).mpr ⟨d.symm,hy⟩
    exact ⟨f.symm,g.symm,e.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rw [Nat.mod_add_div,Nat.mod_add_div]

private theorem two (h : a < b) (k : c < b) :
    a + b * x < c + b * y ↔ x < y ∨ x = y ∧ a < c := by
  constructor
  · intro l
    rcases lt_trichotomy x y with lt | eq | gt
    · exact .inl lt
    · exact .inr ⟨eq,by rw [eq] at l; omega⟩
    · have := block k gt
      omega
  · rintro (lt | ⟨rfl,u⟩)
    · exact (block h lt).trans_le (Nat.le_add_left ..)
    · omega

theorem pack_lt (h : y < b) (k : z < b) (l : v < b) (m : a < b) :
    pack b x y z < pack b u v a ↔ x < u ∨ x = u ∧ (y < v ∨ y = v ∧ z < a) := by
  have e : y + b*x = v + b*u ↔ x = u ∧ y = v := by
    constructor
    · intro eq
      rcases lt_trichotomy x u with lt | rfl | gt
      · have := block h lt
        omega
      · exact ⟨rfl,by omega⟩
      · have := block l gt
        omega
    · rintro ⟨rfl,rfl⟩
      rfl
  unfold pack
  rw [two k m,two h l,e]
  tauto

end GIE.WL
