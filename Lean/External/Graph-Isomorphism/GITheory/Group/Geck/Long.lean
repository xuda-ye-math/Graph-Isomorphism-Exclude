module

public import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basic

@[expose] public section

/-!
# Length-two strings at a long simple root

We use integral root data so the same matrices can later be reduced
to any field. The local long-root condition is a bound on one
column of the pairing, with the root and its opposite excluded.
-/

namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {i j k : ι}

def Long (P : RootPairing ι ℤ M N) (i : ι) : Prop :=
  ∀ j, j ≠ i → j ≠ P.reflectionPerm i i → -1 ≤ P.pairing j i ∧ P.pairing j i ≤ 1

theorem reflect (P : RootPairing ι ℤ M N) (i j : ι) :
    P.pairing (P.reflectionPerm i j) i = -P.pairing j i := by
  rw [← P.pairing_reflectionPerm,P.pairing_reflectionPerm_self_right]

theorem opposite (P : RootPairing ι ℤ M N) (i : ι) : P.reflectionPerm i i ≠ i := by
  intro he
  have hh := reflect P i i
  rw [he,P.pairing_same] at hh
  omega

theorem Long.bounds (h : Long P i) (j : ι) :
    -2 ≤ P.pairing j i ∧ P.pairing j i ≤ 2 := by
  by_cases hp : j = i
  · rw [hp,P.pairing_same]; omega
  by_cases hm : j = P.reflectionPerm i i
  · rw [hm,reflect,P.pairing_same]; omega
  have := h j hp hm
  omega

theorem Long.add (h : Long P i) : P.root k = P.root i + P.root j ↔
    P.pairing j i = -1 ∧ k = P.reflectionPerm i j := by
  have ht (he : P.pairing j i = -1) :
      P.root (P.reflectionPerm i j) = P.root i + P.root j := by
    simp [P.root_reflectionPerm,P.reflection_apply_root,he,add_comm]
  refine ⟨fun he => ?_,fun ⟨hw,hk⟩ => hk ▸ ht hw⟩
  have hw := congrArg (P.coroot' i) he
  rw [map_add,P.root_coroot'_eq_pairing,P.root_coroot'_eq_pairing,
    P.root_coroot'_eq_pairing,P.pairing_same] at hw
  have hj : j ≠ P.reflectionPerm i i := by
    rintro rfl
    apply P.ne_zero k
    rw [he,P.root_reflectionPerm,P.reflection_apply_self,add_neg_cancel]
  have hk : k ≠ i := by
    rintro rfl
    exact P.ne_zero j (add_left_cancel (he.symm.trans (add_zero _).symm))
  have hj' : j ≠ i := by
    intro hj'
    have := h.bounds k
    rw [hj',P.pairing_same] at hw
    omega
  have hk' : k ≠ P.reflectionPerm i i := by
    intro hk'
    have := h.bounds j
    rw [hk',reflect,P.pairing_same] at hw
    omega
  have := h j hj' hj
  have := h k hk hk'
  have hh : P.pairing j i = -1 := by omega
  exact ⟨hh,P.root.injective (he.trans (ht hh).symm)⟩

theorem Long.sub (h : Long P i) : P.root k = P.root j - P.root i ↔
    P.pairing j i = 1 ∧ k = P.reflectionPerm i j := by
  rw [eq_sub_iff_add_eq,add_comm,eq_comm,h.add]
  constructor
  · rintro ⟨hw,rfl⟩
    rw [reflect,hw,P.reflectionPerm_involutive i k]
    exact ⟨by omega,rfl⟩
  · rintro ⟨hw,rfl⟩
    rw [reflect,hw,P.reflectionPerm_involutive i j]
    exact ⟨rfl,rfl⟩

variable [Finite ι]

theorem Long.bot (h : Long P i) (hj : P.pairing j i = -1) :
    P.chainBotCoeff i j = 0 := by
  apply chainBotCoeff_eq_zero_iff.mpr
  right
  rintro ⟨k,hk⟩
  have := (h.sub.mp hk).1
  omega

theorem Long.top (h : Long P i) (hj : P.pairing j i = 1) :
    P.chainTopCoeff i j = 0 := by
  apply chainTopCoeff_eq_zero_iff.mpr
  right
  rintro ⟨k,hk⟩
  rw [add_comm] at hk
  have := (h.add.mp hk).1
  omega

end GI.Geck
