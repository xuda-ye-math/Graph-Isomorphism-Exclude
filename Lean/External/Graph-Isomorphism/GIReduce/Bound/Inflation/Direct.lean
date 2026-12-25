module

public import GIReduce.Bound.Small.Nonlocal
public import GIReduce.Bound.Layers.Dimensions

@[expose] public section

/-!
# Direct intersections with a logarithmically enlarged parameter

The direct service is uniform over degree parameters. Raising the
parameter to `d + ⌈log₂ N⌉` lets a fixed power of P absorb polynomial
factors in the logarithm of the input size. The direct routine is
charged at its single exponential W, including its elementary exits.
-/

namespace GI

theorem GammaHat.increase {d D : ℕ} {G : Type*} [Group G] (h : GammaHat d G)
    (hd : d ≤ D) : GammaHat D G := by
  refine ⟨h.1, fun S _ _ hs => ?_⟩
  obtain ⟨f,hf⟩ := h.2 S hs
  exact GammaHat.simple (GammaHat.of_injective f hf (GammaHat.perm (by simpa using hd)))

namespace Faithful

variable {d k e a N : ℕ}

theorem Direct.single_price (S : Direct d k) (hd : 5 ≤ d) (h : S.Priced a)
    (x : Input d) (hs : x.degree ≤ ceiling d k) :
    (S.solve x hs).2 ≤ (Scales.mk d).W ^ Direct.exponent k a := by
  have ht : 2 ≤ (Scales.mk d).W := Nat.le_self_pow (show d ≠ 0 by omega) _
  exact Tables.Size.plus ht (Direct.quick_price hd x hs) (S.remaining_price hd h x hs)

namespace Inflated

abbrev degree (d N : ℕ) := d + Nat.clog 2 N

abbrev scale (d N : ℕ) := Scales.mk (degree d N)

theorem le (d N : ℕ) : d ≤ degree d N := Nat.le_add_right _ _

theorem large (hd : 5 ≤ d) (N : ℕ) : 5 ≤ degree d N := hd.trans (le d N)

theorem index_base (d N : ℕ) : d + 2 + Nat.clog 2 N ≤ (scale d N).P := by
  simpa only [scale,degree,Nat.add_right_comm d 2] using (scale d N).degree_le_P

theorem parameter (d N : ℕ) : (Scales.mk d).P ≤ (scale d N).P := by
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (Nat.add_le_add_right (le d N) 2)) _)

theorem single_bound (hn : 2 ≤ N) : (scale d N).W ≤ Layer.allowance d N := by
  rw [Layer.allowance, projectedCap]
  change 2 ^ (d + Nat.clog 2 N) ≤ _
  rw [Nat.pow_add]
  refine Nat.mul_le_mul (Scales.mk d).W_le_F ((Binary.pow_clog_le hn).trans ?_)
  exact (Nat.mul_le_mul_right N hn).trans (by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide))

theorem parameter_bound (hd : 5 ≤ d) (hn : 2 ≤ N) :
    (scale d N).P ≤ (Layer.allowance d N)^64 :=
  ((scale d N).P_le_W_pow ((by decide : 2 ≤ 5).trans (large hd N))).trans
    (Nat.pow_le_pow_left (single_bound hn) _)

abbrev Family (k : ℕ) := ∀ (D : ℕ), 5 ≤ D → LargeDirect D k

variable (L : Family k) (hd : 5 ≤ d) (e : ℕ)

def solve (x : Input (degree d N)) (hx : x.degree ≤ ceiling (degree d N) k) : x.Reply × ℕ :=
  ((L _ (large hd N)).extend e).solve x hx

theorem correct (hc : ∀ D h, (L D h).Correct) (x : Input (degree d N))
    (hx : x.degree ≤ ceiling (degree d N) k) : x.Good (solve L hd e x hx).1 :=
  Direct.correct _ (LargeDirect.correct _ (hc _ _)) _ _

def exponent (k e a : ℕ) := Direct.exponent k (LargeDirect.exponent k e a)

theorem priced (hp : ∀ D h, (L D h).Priced a) (hn : 2 ≤ N) (x : Input (degree d N))
    (hx : x.degree ≤ ceiling (degree d N) k) :
    (solve L hd e x hx).2 ≤ (Layer.allowance d N)^exponent k e a :=
  (Direct.single_price _ (large hd N) (LargeDirect.priced _ (large hd N) (hp _ _)) x hx).trans
    (Nat.pow_le_pow_left (single_bound hn) _)

end Inflated
end Faithful
end GI
