module

public import GITheory.Group.Height.Primitive.Active
public import GITheory.Group.Simple.Alternating.FixedPoint
public import GITheory.Group.Simple.Transitive

@[expose] public section

/-!
# Degree of a transitive alternating power

Each proper projection costs a full natural degree. A full projection
always has a partner, and the order of the simple group pays for the
two natural degrees together.
-/

namespace GI.Height.Primitive

open GI.Simple Equiv

variable {T I X : Type} [Group T] [Finite T] [IsSimpleGroup T] {v : ℕ}

omit [Finite T] [IsSimpleGroup T] in
theorem alternating_size (hv : 5 ≤ v) (e : T ≃* alternatingGroup (Fin v)) :
    2 * Nat.card T = v.factorial := by
  have : Nontrivial (Fin v) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [Nat.card_congr e.toEquiv,two_mul_nat_card_alternatingGroup,Nat.card_perm,
    Nat.card_fin]

theorem minimum (hv : 5 ≤ v) (e : T ≃* alternatingGroup (Fin v)) :
    v ≤ minIndex T := by
  have hn : {n : ℕ | ∃ K : Subgroup T, K ≠ ⊤ ∧ K.index = n}.Nonempty :=
    ⟨_, ⊥, bot_ne_top, rfl⟩
  obtain ⟨K,hk,heq⟩ := Nat.sInf_mem hn
  unfold minIndex
  rw [← heq]
  have he := alternating_size hv e
  have hm := Nat.mul_lt_mul_of_pos_right (show 2 < v by omega) (Nat.factorial_pos (v-1))
  have hs := Nat.factorial_succ (v-1)
  rw [Nat.sub_add_cancel (by omega)] at hs
  have hl := GI.Alternating.large_index
    (show (v-1).factorial < Nat.card T by omega) K hk
  omega

private theorem square_factorial (hv : 5 ≤ v) : 2 * v ^ 2 ≤ v.factorial := by
  induction v, hv using Nat.le_induction with
  | base => decide
  | succ v hv ih =>
    rw [Nat.factorial_succ]
    exact le_trans (by nlinarith : 2 * (v+1)^2 ≤ (v+1) * (2 * v^2))
      (Nat.mul_le_mul_left _ ih)

variable [Finite I] [Group.IsPerfect T]

theorem degree (hv : 5 ≤ v) (e : T ≃* alternatingGroup (Fin v))
    (ρ : RightAction (I → T) X) (ht : ρ.Transitive)
    (hf : Function.Injective ρ.toPerm) (x : X) :
    v ^ Nat.card I ≤ Nat.card X := by
  let _ := Fintype.ofFinite I
  let p := projection (ρ.stabilizer x)
  have hp := stabilizer_partners ρ ht hf x
  have hk : jointKernel p Finset.univ = ⊥ := by
    apply bot_unique
    intro a ha
    exact Subgroup.mem_bot.mpr (projection_separates _ a (fun i =>
      (mem_jointKernel p _ a).mp ha i (Finset.mem_univ _)))
  have hl := minimum hv e
  have ht' : v^2 ≤ Nat.card T := by
    have := square_factorial hv
    have := alternating_size hv e
    omega
  have h := count_coordinates p _ hp v (Nat.card T) 1 (hl.trans minIndex_le_card)
    (fun i hi => by
      rw [pow_one]
      exact (Nat.mul_le_mul_left _ hl).trans (range_bound (p i) hi))
    (fun i _ => by
      rw [pow_one,pow_two (Nat.card T)]
      exact Nat.mul_le_mul (p i).range.card_le_card_group ht')
  have hc := ht.card x
  rw [Nat.card_fun] at hc
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := ρ.stabilizer x))
  rw [← hc]
  simpa [hk,Nat.card_eq_fintype_card (α := I)] using h

end GI.Height.Primitive

