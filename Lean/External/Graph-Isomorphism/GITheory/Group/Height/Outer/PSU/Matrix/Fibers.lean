module

public import GITheory.Group.Height.Outer.PSU.Matrix.Kernel

@[expose] public section

/-!
# Transport of the fibers of the translation group

Assume an automorphism preserves translations and fixes their central
root pointwise. Its action on all parameters over x is determined by
its value at a single admissible pair over x.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]

theorem Admissible.difference {x : ι → F} {z t : F} (h : Admissible x z)
    (k : Admissible x t) : Admissible (0 : ι → F) (t-z) := by
  rw [Admissible,zero_B,star_sub]
  have h' : t + star t = z + star z := Eq.trans k (Eq.symm h)
  linear_combination h'

theorem shift_difference {x : ι → F} {z t : F} (h : Admissible x z)
    (k : Admissible x t) : shift x z h * shift 0 (t-z) (h.difference k) = shift x t k := by
  rw [shift_mul,shift_eq_iff]
  simp [add_comm z]

def FiberAction (q : SU ι F →* T) (a : MulAut T) (A : (ι → F) → (ι → F))
    (D : (ι → F) → F) : Prop :=
  ∀ x z h, ∃ k, a (q (shift x z h)) = q (shift (A x) (z + D x) k)

theorem fiber_parameters {u : F} (hu : star u ≠ u) (q : SU ι F →* T) (a : MulAut T)
    (ht : (translations q).map a.toMonoidHom = translations q)
    (hr : ∀ z h, a (q (shift 0 z h)) = q (shift 0 z h)) :
    ∃ A D, FiberAction q a A D := by
  have point (x : ι → F) :
      ∃ y d, ∀ t k, ∃ k', a (q (shift x t k)) = q (shift y (t+d) k') := by
    obtain ⟨z,h⟩ := exists_admissible hu x
    have hm : a (q (shift x z h)) ∈ translations q := by
      rw [← ht]
      exact ⟨_,(mem_translations q _).mpr ⟨x,z,h,rfl⟩,rfl⟩
    obtain ⟨y,s,l,he⟩ := (mem_translations q _).mp hm
    refine ⟨y,s-z,fun t k => ?_⟩
    have ha : Admissible y (t + (s-z)) := by
      have hd := h.difference k
      have hw := l.mul hd
      simpa only [add_zero,B_zero,sub_zero,← add_sub_assoc,add_comm s t] using hw
    refine ⟨ha,?_⟩
    rw [← shift_difference h k,map_mul,map_mul,← he,hr,← map_mul,shift_mul]
    exact congrArg q (shift_eq_iff.mpr (by simp [← add_sub_assoc,add_comm s t]))
  choose A D he using point
  exact ⟨A,D,he⟩

end GI.Height.OuterBudget.Unitary
