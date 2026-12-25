module

public import GIReduce.LogSquared.Tables.Core

@[expose] public section

/-!
# A large supported SL inside a point stabilizer

The loss is measured in the ambient vector count and the original
index. There is no factor depending on the number of frame changes.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

open GI.LogSquared.Dense
variable {l k : ℕ}

variable [Finite F]

theorem strong_irreducible (H : Subgroup SL(m,F)) (hm : baseLoss < m)
    (hh : H.index^indexLoss < Nat.card F^(m*m))
    (hs : SimpleAction (natural H)) : H = ⊤ := by
  have hn : 2*indexLoss < m := hm
  have hr : 10000 ≤ indexLoss := le_rfl
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let c := m / 40
  let a := m - 8*c
  have ht := room Nat.card_pos hr hn hh (rfl : c = m/40)
  obtain ⟨f,hf,hg⟩ := Block.consecutive H (a := a) (by omega) (by omega) ht
  apply full_group H hs hf
  rw [Fintype.card_fin]
  omega

theorem core_exists (τ : RightAction SL(m,F) (Fin n)) (i : Fin n) :
    Core (τ.stabilizer i) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let H := τ.stabilizer i
    by_cases hm : m ≤ baseLoss
    · apply trivial_core
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (pow_pos Nat.card_pos _) hm).trans
        (Nat.le_mul_of_pos_right _ (pow_pos Subgroup.index_pos _))
    by_cases hh : Nat.card F^(m*m) ≤ H.index^indexLoss
    · exact trivial_core H (hh.trans (Nat.le_mul_of_pos_left _ (pow_pos (pow_pos Nat.card_pos _) _)))
    by_cases hz : ∃ z : Frame F m, Frame.fits τ i z
    · obtain ⟨z,hz⟩ := hz
      exact return_core τ i z hz (ih z.rest z.smaller_dim (Frame.nextAction τ z))
    have hs : SimpleAction (natural H) := by
      intro U hu
      by_contra! hn
      exact hz (find_frame τ i U (fun g hg v hv => hu ⟨g,hg⟩ v hv) hn.1 hn.2)
    change Core H
    rw [strong_irreducible H (lt_of_not_ge hm) (lt_of_not_ge hh) hs]
    exact entire_core

end GI.LogSquared.Star.Linear
