module

public import GITheory.Group.Geck.Longest

@[expose] public section

/-!
# A root one step lower in a string

The predecessor defaults to the same index at the bottom. Terms
using that default have zero binomial coefficient.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {i j k : ι}
open scoped Classical

def prev (P : RootPairing ι ℤ M N) (i k : ι) : ι :=
  if h : ∃ j, P.root k = P.root i + P.root j then h.choose else k

theorem prev_of_add (h : P.root k = P.root i + P.root j) : prev P i k = j := by
  have he : ∃ j, P.root k = P.root i + P.root j := ⟨j,h⟩
  unfold prev
  split
  next h' => exact P.root.injective (add_left_cancel (h'.choose_spec.symm.trans h))
  next h' => exact (h' he).elim

variable [Finite ι]

theorem prev_spec (h : 0 < P.chainBotCoeff i k) :
    P.root k = P.root i + P.root (prev P i k) := by
  have h' : ¬ (P.root k - P.root i ∉ Set.range P.root) :=
    fun hn => h.ne' (chainBotCoeff_eq_zero_iff.mpr (Or.inr hn))
  obtain ⟨j,hj⟩ := not_not.mp h'
  rw [eq_sub_iff_add_eq,add_comm,eq_comm] at hj
  rwa [prev_of_add hj]

theorem bot_self (P : RootPairing ι ℤ M N) (i : ι) : P.chainBotCoeff i i = 0 := by
  by_contra hn
  have hh := prev_spec (Nat.pos_of_ne_zero hn)
  exact P.ne_zero _ (add_left_cancel (hh.symm.trans (add_zero _).symm))

theorem bot_opposite (P : RootPairing ι ℤ M N) (i : ι) :
    P.chainBotCoeff i (P.reflectionPerm i i) = 0 := by
  rw [P.chainBotCoeff_reflectionPerm_right]
  exact chainTopCoeff_of_not_linearIndependent (fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (h.injective rfl))

variable [P.IsReduced]

theorem bot_of_add (h : P.root k = P.root i + P.root j) :
    P.chainBotCoeff i k = P.chainBotCoeff i j + 1 := by
  have hi := P.linearIndependent_of_add_mem_range_root' (i := i) (j := j) ⟨k,h⟩
  exact chainBotCoeff_of_add hi (by rw [add_comm]; exact h)

theorem bot_prev (h : 0 < P.chainBotCoeff i k) :
    P.chainBotCoeff i k = P.chainBotCoeff i (prev P i k) + 1 :=
  bot_of_add (prev_spec h)

theorem prev_ne (h : 0 < P.chainBotCoeff i k) : prev P i k ≠ i := by
  have he := P.linearIndependent_of_add_mem_range_root' (i := i) (j := prev P i k)
    ⟨k,prev_spec h⟩
  intro hn
  rw [hn] at he
  exact (by decide : (0 : Fin 2) ≠ 1) (he.injective rfl)

theorem bot_le_three (P : RootPairing ι ℤ M N) [P.IsReduced] (i k : ι) :
    P.chainBotCoeff i k ≤ 3 := by
  let _ := torsionFree P
  exact (Nat.le_add_right _ _).trans (P.chainBotCoeff_add_chainTopCoeff_le_three (i := i) (j := k))

theorem Long.bot_eq (h : Long P i) (k : ι) : P.chainBotCoeff i k =
    if P.pairing k i = 1 then 1 else 0 := by
  by_cases he : 0 < P.chainBotCoeff i k
  · obtain ⟨hw,hr⟩ := h.add.mp (prev_spec he)
    have hk : P.pairing k i = P.pairing (P.reflectionPerm i (prev P i k)) i :=
      congrArg (fun j => P.pairing j i) hr
    rw [reflect,hw] at hk
    rw [bot_prev he,h.bot hw,hk]
    decide
  · have hk : P.pairing k i ≠ 1 := by
      intro hh
      have ha := (h.add (j := P.reflectionPerm i k) (k := k)).mpr (by
        rw [reflect,hh,P.reflectionPerm_involutive]; exact ⟨rfl,rfl⟩)
      rw [bot_of_add ha] at he
      omega
    simp [hk,Nat.eq_zero_of_not_pos he]

end GI.Geck
end
