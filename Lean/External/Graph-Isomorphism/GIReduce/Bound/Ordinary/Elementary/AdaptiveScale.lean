module

public import GIReduce.Bound.Ordinary.Elementary.MixedPadding
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# Adapting the mixed parameter to every module dimension

The fixed padding pays for the coefficients of the local order bounds.
A second floor just above the square root of the binary log dimension
makes room for all positions. Its contribution to the exponential
parameter is at most the sixteenth power of the dimension.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

noncomputable def adaptive (d m : ℕ) : Scales :=
  ⟨max (Scales.mk d).vectorPad.d ((Nat.log 2 m).sqrt + 1)⟩

theorem adaptive_pad (d m : ℕ) :
    (Scales.mk d).vectorPad.d ≤ (adaptive d m).d :=
  le_max_left _ _

theorem adaptive_ge (d m : ℕ) : d ≤ (adaptive d m).d :=
  (Scales.mk d).vectorPad_ge.trans (adaptive_pad d m)

theorem adaptive_log (d m : ℕ) : Nat.log 2 m + 1 ≤ (adaptive d m).d ^ 2 :=
  (Nat.succ_le_succ_sqrt' _).trans (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem adaptive_limit (d m : ℕ) : vectorLimit d ≤ 100000*(adaptive d m).r^2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.clog_mono_right 2 (Nat.add_le_add_right (adaptive_pad d m) 2)) _)

theorem adaptive_depth (d m : ℕ) :
    (adaptive d m).d^10 ≤ 2^(100000*(adaptive d m).r^2) := by
  let s := adaptive d m
  have h : s.d ≤ 2 ^ s.r := (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)
  refine (Nat.pow_le_pow_left h 10).trans ?_
  rw [← pow_mul,mul_comm s.r]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))

variable {d m : ℕ}

theorem adaptive_gamma {L : Type} [Group L] (h : Gamma d L) :
    Gamma (adaptive d m).d L := by
  classical
  refine ⟨h.1,?_⟩
  intro S _ _ hs hn
  obtain ⟨f,hf⟩ := h.2 S hs hn
  let e := Fin.castLEEmb (adaptive_ge d m)
  exact ⟨(Equiv.Perm.viaEmbeddingHom e).comp f,(Equiv.Perm.viaEmbeddingHom_injective e).comp hf⟩

private theorem sqrt_cost (n : ℕ) (hn : 0 < n) :
    (n.sqrt+1)*loglogUp (n.sqrt+1) ≤ n*16 := by
  have h (u : ℕ) : loglogUp u ≤ u + 6 := by
    have := Nat.log_le_self 2 (u+4)
    have := Nat.log_le_self 2 (1 + Nat.log 2 (u+4))
    unfold loglogUp
    omega
  apply (Nat.mul_le_mul_left _ (h _)).trans
  nlinarith [Nat.sqrt_le n,Nat.sqrt_le_self n]

theorem adaptive_F (hd : 5 ≤ d) (hm : 0 < m) :
    (adaptive d m).F ≤ (Scales.mk d).F ^ Scales.vectorPadFactor * m^16 := by
  let s := Scales.mk d
  rcases le_total ((Nat.log 2 m).sqrt+1) s.vectorPad.d with h|h
  · have he : adaptive d m = s.vectorPad := by rw [adaptive,max_eq_left h]
    rw [he]
    exact (s.vectorPad_F hd).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm))
  have hp : 0 < Nat.log 2 m := by
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,Nat.sqrt_zero] at h
    have h' : 5 ≤ s.vectorPad.d := hd.trans s.vectorPad_ge
    exact (by decide : ¬ 5 ≤ 0+1) (h'.trans h)
  have he : (adaptive d m).d = (Nat.log 2 m).sqrt+1 := max_eq_right h
  rw [Scales.F,he]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (sqrt_cost _ hp)).trans ?_
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hm.ne') _).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos s.F_pos))

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
