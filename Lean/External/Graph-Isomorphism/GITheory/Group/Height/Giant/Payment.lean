module

public import GITheory.Group.Height.Giant.Peel
public import GITheory.Group.Height.Solvable.Outer

@[expose] public section

/-!
# The two branches of the large-factor payment

The upper quotient and the action on the selected simple factor are
paid separately. Only the derived layers of the kernel are added to
both branches.
-/

namespace GI.Height.Giant

open Subgroup ChiefStep Simple

variable {G : Type} [Group G] [Finite G] {A B V : Subgroup G}
    [A.Normal] [B.Normal] {t : ℕ}

theorem Chosen.payment (h : Chosen t A B)
    (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : cutoff ≤ t)
    (hb : B ≤ V) (hv : volume V ≤ t) (hi : t ≤ 2^20*(t-volume V)^2) :
    ∃ q e : ℕ, Subgroup.derivedSeries A q = ⊥ ∧
      (TypeI (sectionGroup A B) → OuterBudget.Fits (sectionGroup A B) e) ∧
      q + (1 + (peak (sectionGroup B V) + slack (2*t))) + 1 ≤ multiplier*cap t ∧
      q + (price (sectionGroup A B) + e) + 1 ≤ multiplier*cap t := by
  have := h.simple
  have := h.perfect
  let S := sectionGroup A B
  let x := volume S
  let a := t-x
  have he : volume B = volume A + x := volume.interval h.strict.le
  have hf := volume.interval hb
  have hh : 15*t < 16*x := h.high
  have hab : volume A ≤ a := by unfold a; omega
  have hnt : t = x+a := by unfold a; omega
  have hgap : t ≤ 2^20*a^2 := hi.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨q,hd,hq,_⟩ := h.peel main estimates ht (by omega)
  have hs : Steps x a q := hq.mono hab
  have hpay : q + (1 + (peak (sectionGroup B V) + slack (2*t))) + 1 ≤ multiplier*cap t := by
    have hm := hs.quotient ht hh.le hnt hgap (le_refl _)
    have hu : volume (sectionGroup B V) ≤ a := by omega
    have hk := (peak.bound (sectionGroup B V)).trans
      (Nat.mul_le_mul_left multiplier (cap.mono hu))
    omega
  have hl := price_other h.ordinary
  change price S = multiplier * cap x at hl
  by_cases hs' : TypeI S
  · obtain ⟨e,hb',hd'⟩ := (estimates S).at_volume
      (by have := floor_cutoff.trans ht; omega : CFSG.Scale.floor ≤ x) le_rfl
    have hx : x < cutoff := (typeI_other h.ordinary).mp hs'
    exact ⟨q,e,hd,fun _ => hd',hpay,by
      rw [hl]
      exact hs.simple ht hh.le hnt hgap (Or.inr ⟨hx,by omega⟩)⟩
  exact ⟨q,0,hd,fun hw => (hs' hw).elim,hpay,by
    rw [hl]
    exact hs.simple ht hh.le hnt hgap (Or.inl rfl)⟩

end GI.Height.Giant

