module

public import GITheory.LogSquared.Polar.Difference

@[expose] public section

/-!
# Moving a matrix unit to another off-diagonal position
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F] {k : ℕ}
    {i j p q : Fin k}

theorem move_left (h : i ≠ j) (hp : p ≠ j) (x : F) :
    changeBy p i 1 1 (single i j x) = single p j x := by
  ext u v
  by_cases hu : u = p
  · subst u
    by_cases hv : v = p
    · subst v
      rw [corner]
      simp [h.symm,hp.symm]
    rw [horizontal _ _ _ hv]
    simp [single_apply]
  by_cases hv : v = p
  · subst v
    rw [vertical _ _ _ hu]
    simp [h.symm,Ne.symm hu]
  rw [off _ _ _ hu hv]
  simp [Ne.symm hu]

theorem move_right (h : i ≠ j) (hq : i ≠ q) (x : F) :
    changeBy q j 1 1 (single i j x) = single i q x := by
  ext u v
  by_cases hv : v = q
  · subst v
    by_cases hu : u = q
    · subst u
      rw [corner]
      simp [h,hq]
    rw [vertical _ _ _ hu]
    simp [single_apply]
  by_cases hu : u = q
  · subst u
    rw [horizontal _ _ _ hv]
    simp [h,hq]
  rw [off _ _ _ hu hv]
  simp [Ne.symm hv]

theorem spare (hk : 4 ≤ k) (x y z : Fin k) : ∃ a : Fin k, a ≠ x ∧ a ≠ y ∧ a ≠ z := by
  have hc : ({x,y,z} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    have h := Finset.card_insert_le x ({y,z} : Finset (Fin k))
    have h' := Finset.card_insert_le y ({z} : Finset (Fin k))
    rw [Finset.card_singleton] at h'
    omega
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨a,by simpa using ha⟩

end GI.LogSquared.Polar
