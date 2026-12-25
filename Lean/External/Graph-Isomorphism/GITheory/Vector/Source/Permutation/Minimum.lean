module

public import GITheory.Group.Simple.Partners

@[expose] public section

/-!
# The least proper index in a nonabelian group

A noncentral element has a proper centralizer with at least two
elements. This saves the bit needed to round a factor order down
while rounding its minimum degree up.
-/

namespace GI.Simple

open Subgroup

variable {T S : Type*} [Group T] [Group S]

private theorem transfer_index (e : T ≃* S) {m : ℕ} :
    (∃ K : Subgroup S, K ≠ ⊤ ∧ K.index = m) →
    (∃ L : Subgroup T, L ≠ ⊤ ∧ L.index = m) := by
  rintro ⟨K,hK,rfl⟩
  exact ⟨K.comap e.toMonoidHom,
    fun he => hK (comap_injective (f := e.toMonoidHom) e.surjective
      (he.trans (comap_top _).symm)),
    index_comap_of_surjective (f := e.toMonoidHom) K e.surjective⟩

theorem minIndex_congr (e : T ≃* S) : minIndex T = minIndex S := by
  apply congrArg sInf
  ext m
  exact ⟨transfer_index e.symm,transfer_index e⟩

theorem twice_minIndex_le_card [Finite T] (h : ¬ IsMulCommutative T) :
    2 * minIndex T ≤ Nat.card T := by
  rw [isMulCommutative_iff] at h
  push Not at h
  obtain ⟨x,y,hxy⟩ := h
  let C := centralizer ({x} : Set T)
  have hc : C ≠ ⊤ := fun he =>
    hxy (mem_centralizer_iff.mp (show y ∈ C from he.symm ▸ mem_top y) x rfl)
  have hx : x ∈ C := mem_centralizer_iff.mpr (by rintro _ rfl; rfl)
  have : Nontrivial C := C.nontrivial_iff_ne_bot.mpr (fun he =>
    hxy (by rw [show x = 1 from mem_bot.mp (he ▸ hx),one_mul,mul_one]))
  exact (Nat.mul_le_mul (show 2 ≤ Nat.card C from Finite.one_lt_card) (minIndex_le C hc)).trans
    C.card_mul_index.le

theorem clog_minIndex_le_log_card [Finite T] (h : ¬ IsMulCommutative T) :
    Nat.clog 2 (minIndex T) ≤ Nat.log 2 (Nat.card T) := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card T)
  rw [pow_succ'] at hn
  apply Nat.clog_le_of_le_pow
  exact Nat.le_of_mul_le_mul_left ((twice_minIndex_le_card h).trans hn.le) (by decide : 0 < 2)

end GI.Simple
