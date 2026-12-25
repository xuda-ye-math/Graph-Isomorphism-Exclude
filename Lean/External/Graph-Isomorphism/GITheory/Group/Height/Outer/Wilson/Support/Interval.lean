module

public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-!
# Extending commutator identities from generating sets

Induction on the length of the interval makes the subgroup generated
by the intermediate roots invariant under both endpoints. The two
commutator product identities then extend the containment from a pair
of generating sets to the whole pair of subgroups.
-/

namespace GI.Wilson.Interval

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {A K : Subgroup G} {Y : Set G}

theorem extend_left (hy : closure Y = A) (hn : A ≤ normalizer (K : Set G))
    (b : G) (he : ∀ a ∈ Y, ⁅a,b⁆ ∈ K) : ∀ a ∈ A, ⁅a,b⁆ ∈ K := by
  subst A
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx => exact he x hx
  | one => simp
  | mul x y hx _ ihx ihy =>
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact K.mul_mem ((mem_normalizer_iff.mp (hn hx) _).mp ihy) ihx
  | inv x hx ih =>
    rw [commutatorElement_inv_left,← commutatorElement_inv]
    have hm := (mem_normalizer_iff.mp (hn ((closure Y).inv_mem hx)) _).mp (K.inv_mem ih)
    rwa [inv_inv] at hm

theorem extend {B : Subgroup G} {Z : Set G}
    (hy : closure Y = A) (hz : closure Z = B)
    (hn : A ≤ normalizer (K : Set G)) (hm : B ≤ normalizer (K : Set G))
    (he : ∀ a ∈ Y, ∀ b ∈ Z, ⁅a,b⁆ ∈ K) : ⁅A,B⁆ ≤ K := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  apply extend_left hy hn b _ a ha
  intro u hu
  rw [← commutatorElement_inv]
  apply K.inv_mem
  exact extend_left hz hm u (fun v hv => by
    rw [← commutatorElement_inv]
    exact K.inv_mem (he u hu v hv)) b hb

variable {n : ℕ} (X : Fin n → Subgroup G) (P : Fin n → Prop)

def inside (i j : Fin n) := ⨆ k, ⨆ _ : P k ∧ i < k ∧ k < j, X k

theorem normalize (i j : Fin n)
    (hc : ∀ k, P k → i < k → k < j → ⁅A,X k⁆ ≤ inside X P i j) :
    A ≤ normalizer (inside X P i j : Set G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro a ha
  change inside X P i j ≤ (inside X P i j).comap (MulAut.conj a).toMonoidHom
  apply iSup_le
  intro k
  apply iSup_le
  rintro h x hx
  change MulAut.conj a x ∈ inside X P i j
  rw [conj_eq_commutatorElement_mul]
  apply Subgroup.mul_mem
  · exact hc k h.1 h.2.1 h.2.2 (commutator_mem_commutator ha hx)
  exact (le_iSup_of_le k (le_iSup_of_le h le_rfl) : X k ≤ inside X P i j) hx

theorem commutator (Y : Fin n → Set G) (gen : ∀ i, closure (Y i) = X i)
    (hcomm : ∀ i j, P i → P j → i < j → ∀ a ∈ Y i, ∀ b ∈ Y j, ⁅a,b⁆ ∈ inside X P i j)
    (i j : Fin n) (hi : P i) (hj : P j) (h : i < j) :
    ⁅X i,X j⁆ ≤ inside X P i j := by
  induction d : j.val-i.val using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    apply extend (gen i) (gen j) _ _ (hcomm i j hi hj h)
    · apply normalize
      intro k hk hik hkj
      refine (ih (k.val-i.val) (by omega) i k hi hk hik rfl).trans ?_
      refine iSup_le fun l => iSup_le fun hl => le_iSup_of_le l ?_
      exact le_iSup_of_le ⟨hl.1,hl.2.1,by omega⟩ le_rfl
    apply normalize
    intro k hk hik hkj
    rw [Subgroup.commutator_comm]
    refine (ih (j.val-k.val) (by omega) k j hk hj hkj rfl).trans ?_
    refine iSup_le fun l => iSup_le fun hl => le_iSup_of_le l ?_
    exact le_iSup_of_le ⟨hl.1,by omega,hl.2.2⟩ le_rfl

end GI.Wilson.Interval
