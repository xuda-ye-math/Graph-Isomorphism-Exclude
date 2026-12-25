module

public import GITheory.Position.Tests

@[expose] public section

/-!
# Commutation on disjoint supports

Being supported in I includes triviality of the local map outside I.
This extra condition is needed even at slots fixed by the permutation.
-/

noncomputable section
namespace GI.Position.WreathAction

variable {S : Type*} [Group S]

theorem perm_inside {X : Type*} {I : Finset X} (π : Equiv.Perm X)
    (h : ∀ x ∉ I, π x = x) {x : X} (hx : x ∈ I) : π x ∈ I ∧ π⁻¹ x ∈ I := by
  constructor
  · by_contra hn
    exact hn ((π.injective (h _ hn)).symm ▸ hx)
  · by_contra hn
    have he := h _ hn
    change π (π.symm x) = π.symm x at he
    rw [Equiv.apply_symm_apply] at he
    exact hn (he ▸ hx)

universe v

variable {A Y : Type v} [Group A] [Fintype Y] (f : S →* Wreath A Y)

theorem commute (hf : Function.Injective f) {K : Subgroup S} {I : Finset Y}
    (hk : (slots f).support K ⊆ I) {g l : S} (hg : g ∈ K) (hl : l ∈ (slots f).lock I) :
    Commute g l := by
  classical
  have h (y) (hy : y ∉ I) : (f g).outer y = y ∧ (f g).base y = 1 := by
    apply (idle_iff _).mp
    have hi : K ≤ (slots f).idle y :=
      by_contra fun hn => hy (hk (Slots.mem_support _ |>.mpr hn))
    exact hi hg
  have h' := (lock_iff f).mp hl
  have pi {z} (hz : z ∈ I) := perm_inside (I := I) (f g).outer (fun y hy => (h y hy).1) hz
  have pl {z} (hz : z ∈ Iᶜ) := perm_inside (I := Iᶜ) (f l).outer (fun y hy =>
    (h' y (by simpa using hy)).1) hz
  apply hf
  rw [map_mul, map_mul]
  apply Wreath.ext
  · funext y
    rw [Wreath.mul_base, Wreath.mul_base]
    by_cases hy : y ∈ I
    · have he := Equiv.Perm.inv_eq_iff_eq.mpr (h' y hy).1.symm
      rw [he,(h' y hy).2,(h' _ (pi hy).2).2,mul_one,one_mul]
    · have he := Equiv.Perm.inv_eq_iff_eq.mpr (h y hy).1.symm
      have hm := Finset.mem_compl.mp (pl (Finset.mem_compl.mpr hy)).2
      rw [he,(h y hy).2,(h _ hm).2,one_mul,mul_one]
  · apply Equiv.Perm.ext
    intro y
    rw [Wreath.mul_outer, Wreath.mul_outer, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hy : y ∈ I
    · rw [(h' y hy).1,(h' _ (pi hy).1).1]
    · have hm := Finset.mem_compl.mp (pl (Finset.mem_compl.mpr hy)).1
      rw [(h y hy).1,(h _ hm).1]

end GI.Position.WreathAction
