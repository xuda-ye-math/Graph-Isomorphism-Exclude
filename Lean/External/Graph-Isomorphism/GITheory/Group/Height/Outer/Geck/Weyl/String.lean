module

public import GITheory.Group.Geck.Predecessor

@[expose] public section

/-!
# Consecutive positions in a root string

Index positions from zero at the bottom of the string. Negating all
roots and reversing the order gives another string in the same
direction. The opposite simple-root operator will use this reversal.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] {i k : ι} {n : ℕ} {r : ℕ → ι}

structure RootString (P : RootPairing ι ℤ M N) (i : ι) (n : ℕ) (r : ℕ → ι) : Prop where
  along : ∀ t < n, P.root (r (t+1)) = P.root i + P.root (r t)
  independent : ∀ t ≤ n, LinearIndependent ℤ ![P.root i,P.root (r t)]
  bot : ∀ t ≤ n, P.chainBotCoeff i (r t) = t
  top : ∀ t ≤ n, P.chainTopCoeff i (r t) = n-t

theorem RootString.reverse (h : RootString P i n r) :
    RootString P i n (fun t => P.reflectionPerm (r (n-t)) (r (n-t))) := by
  constructor
  · intro t ht
    have e := h.along (n-(t+1)) (by omega)
    rw [show n-(t+1)+1 = n-t by omega] at e
    simp only [P.root_reflectionPerm,P.reflection_apply_self]
    rw [e]
    abel
  · intro t ht
    simp only [P.root_reflectionPerm,P.reflection_apply_self,
      LinearIndependent.pair_neg_right_iff]
    exact h.independent _ (by omega)
  · intro t ht
    rw [P.chainBotCoeff_reflectionPerm_right,h.top _ (by omega)]
    omega
  · intro t ht
    rw [P.chainTopCoeff_reflectionPerm_right,h.bot _ (by omega)]

variable [P.IsReduced]

theorem RootString.bound (h : RootString P i n r) : n ≤ 3 := by
  rw [← h.bot n le_rfl]
  exact bot_le_three P _ _

theorem rootString_exists (hk : LinearIndependent ℤ ![P.root i,P.root k]) :
    ∃ r : ℕ → ι, RootString P i (P.chainBotCoeff i k + P.chainTopCoeff i k) r ∧
      r (P.chainBotCoeff i k) = k ∧ r (P.chainTopCoeff i k) = P.reflectionPerm i k := by
  let p := P.chainBotCoeff i k
  let q := P.chainTopCoeff i k
  have he (t : ℕ) : ∃ j, t ≤ p+q → P.root j = P.root k + ((t:ℤ) - p) • P.root i := by
    by_cases ht : t ≤ p+q
    · have hm : P.root k + ((t:ℤ) - p) • P.root i ∈ Set.range P.root :=
        (P.root_add_zsmul_mem_range_iff hk).mpr (by
          change -(p:ℤ) ≤ (t:ℤ) - p ∧ (t:ℤ) - p ≤ q
          omega)
      exact ⟨hm.choose,fun _ => hm.choose_spec⟩
    · exact ⟨k,fun h => (ht h).elim⟩
  choose r hr using he
  have hp : r p = k := P.root.injective (by rw [hr _ (by omega),sub_self,zero_smul,add_zero])
  have hq : r q = P.reflectionPerm i k := by
    have hw : (p : ℤ) - q = P.pairing k i :=
      (P.chainBotCoeff_sub_chainTopCoeff hk).trans (P.algebraMap_pairingIn ℤ k i)
    apply P.root.injective
    rw [hr _ (by omega),P.root_reflectionPerm,P.reflection_apply_root,← hw]
    module
  have hs (t : ℕ) (ht : t < p+q) : P.root (r (t+1)) = P.root i + P.root (r t) := by
    rw [hr _ ht,hr _ ht.le,Nat.cast_succ]
    module
  have hi (t : ℕ) (ht : t ≤ p+q) : LinearIndependent ℤ ![P.root i,P.root (r t)] := by
    rwa [hr _ ht,add_comm (P.root k),LinearIndependent.pair_add_smul_right_iff]
  have hb (t : ℕ) (ht : t ≤ p+q) :
      P.chainBotCoeff i (r t) = P.chainBotCoeff i (r 0) + t ∧
      P.chainTopCoeff i (r 0) = P.chainTopCoeff i (r t) + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have e := hs t ht
      have h₁ := bot_of_add e
      have h₂ := chainTopCoeff_of_add (hi t (by omega)) (k := r (t+1)) (by rw [add_comm (P.root (r t))]; exact e)
      have h₃ := ih (by omega)
      omega
  have h₀ := hb p (by omega)
  rw [hp] at h₀
  refine ⟨r,⟨hs,hi,?_,?_⟩,hp,hq⟩
  · intro t ht
    have := hb t ht
    omega
  · intro t ht
    have := hb t ht
    omega

end GI.Geck.Bruhat
