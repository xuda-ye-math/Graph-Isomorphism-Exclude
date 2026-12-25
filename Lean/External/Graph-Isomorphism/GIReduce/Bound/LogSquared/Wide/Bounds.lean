module

public import GIReduce.Bound.LogSquared.Wide.Origin

@[expose] public section

/-!
# Separating packet length from the recursive degree

The header is polynomial in d and the explicit input. A compact input
makes it polynomial in the original degree and d. Only the former
estimate may be relaxed to a power of the squared-logarithm scale.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
namespace Origin
variable {j : Internal d} (F : Frame j) (w : ℕ)
    (ρ : j.cover.group →* Perm s) (he : F.kernel ⊓ ρ.ker = j.cover.denominator)

variable (p : ℕ)

def size (j : Internal d) (w p : ℕ) := (d+2)^(w+2) * j.measure^(p+2)

theorem degree (hj : j.Compact) :
    size j w p ≤ (d+2+j.degree)^(w+2+5*(p+2)) := by
  rw [size,pow_add _ (w+2),pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left ((j.compressed_size hj).trans (Nat.pow_le_pow_left (by omega) _)) _)

theorem lower (j : Internal d) :
    j.measure ≤ size j w p ∧ j.measure^2 ≤ size j w p ∧ width d w + 1 ≤ size j w p := by
  have hm := j.min_measure
  have h : j.measure^2 ≤ size j w p :=
    (Nat.pow_le_pow_right (by omega : 0 < j.measure) (by omega : 2 ≤ p+2)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  refine ⟨(Nat.le_self_pow (by decide) _).trans h,h,?_⟩
  apply le_trans _ (Nat.le_mul_of_pos_right ((d+2)^(w+2))
    (Nat.pow_pos (by omega : 0 < j.measure) (n := p+2)))
  rw [pow_succ _ (w+1),width]
  have hx := Nat.mul_le_mul_left ((d+2)^(w+1)) (by omega : 2 ≤ d+2)
  have hy : 0 < (d+2)^(w+1) := Nat.pow_pos (by omega)
  omega

def bits (w p : ℕ) : Monomial := ⟨(w+2)*42,(p+2)*42⟩

theorem transmit (j : Internal d) :
    (size j w p)^42 ≤ (bits w p).eval (scale d) j.measure := by
  rw [size,mul_pow,bits,Monomial.eval,pow_mul,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Scales.mk d).degree_le_P _) _)

variable {c : Rules} {t : ℕ}

theorem room (ht : t ≤ width d w) (hs : s+1 ≤ size j w p)
    (hb : (bits w p).eval (scale d) j.measure ≤ c.prices.bits.eval (scale d) j.measure)
    (hl : s+1 ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)) :
    Room F c w (base F w ρ he) (size j w p) t := by
  obtain ⟨hm,hsq,hq⟩ := lower w p j
  refine ⟨ht,j.min_measure.trans hm,j.header.1.trans hm,hs,(Nat.succ_le_succ ht).trans hq,
    j.header.2.1.trans hm,F.short.trans hsq,Nat.zero_le _,?_,(transmit w p j).trans hb,?_,hl,?_⟩
  · change (j.cover.generators.map ρ.rangeRestrict).length ≤ _
    rw [List.length_map]
    exact j.header.2.1.trans hm
  · exact (show F.topLog ≤ F.scale by unfold Frame.scale; omega).trans
      (Nat.le_mul_of_pos_right _ (c.ambient.pos (by omega) (Nat.succ_pos _)))
  intro hf
  change (top F w).logIndex ≤ _
  rw [index,hf]
  exact Nat.zero_le _

end Origin
end GI.LogSquared.Wide
