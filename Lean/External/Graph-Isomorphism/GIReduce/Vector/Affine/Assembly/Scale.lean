module

public import GIReduce.Vector.Affine.Assembly.Price
public import GIReduce.Vector.Affine.Assembly.Pull
public import GIReduce.Bound.Inflation.Direct

@[expose] public section

/-!
# Charging the diagonal call using the module dimension

Only this complexity estimate uses a small-module hypothesis. The
transport and recovery proofs work in every dimension. The auxiliary
degree is the original composition bound plus the binary length of
the external size parameter.
-/

namespace GI.Vector.Affine

open GI.Faithful GI.Tables

universe v
variable {p d k s a c : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d}

theorem Frame.dimension_le (N : Frame.{0,v} p P d) {r : ℕ}
    (h : Nat.card N.V ≤ 2 ^ r) : N.dimension ≤ r := by
  rw [N.dimension_eq]
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (Fact.out (p := p.Prime)).two_le _).trans h)

namespace Short

def power (a k : ℕ) := k + max 33 a

theorem degree_large (hs : 16 ≤ s) (hd : p ≤ d) : 5 ≤ Inflated.degree d s := by
  have h := (Fact.out (p := p.Prime)).two_le
  have he := Nat.clog_mono_right 2 hs
  have hf : 4 ≤ Nat.clog 2 16 := by decide
  unfold Inflated.degree
  omega

theorem scaled (hs : 16 ≤ s) : (Inflated.scale d s).W ≤ projectedCap d s ^ 2 := by
  change 2 ^ (d + Nat.clog 2 s) ≤ _
  rw [Nat.pow_add]
  apply (Nat.mul_le_mul (Scales.mk d).W_le_F (Binary.pow_clog_le (by omega : 1 < s))).trans
  rw [projectedCap,mul_pow,sq s]
  exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.mul_le_mul_right _ (by omega))

def diagonalExponent (a k c : ℕ) := 2 * Window.exponent (power a k) c 1

theorem diagonal [DecidableEq P] (f : N.G →* Perm s) (E : Engine) (hc : E.algorithm.Priced c)
    (b : Option (GeneratorCoset (Perm s))) {z : ℕ} (hz : 16 ≤ z)
    (hd : p ≤ d) (hm : s ≤ ceiling (Inflated.degree d z) (power a k)) :
    (N.solve f E b).2 ≤ projectedCap d z ^ diagonalExponent a k c := by
  cases b with
  | none => exact Nat.zero_le _
  | some b =>
    rw [diagonalExponent,pow_mul]
    exact (priced (N.image f) b (degree_large hz hd) hm E hc).trans
      (Nat.pow_le_pow_left (scaled hz) _)

end Short

namespace Job.Seed.Service

variable {x : Job N} {w : x.Seed} [DecidableEq P] {i : w.Index} (L : Service a w i)

theorem small_domain (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
    (hm : Nat.card N.V ≤ 2^((d+2+Nat.clog 2 s)^k)) :
    L.chart.width ≤ ceiling (Inflated.degree d s) (Short.power a k) := by
  let C := Inflated.scale d s
  have hr : w.points.length ≤ C.P ^ k := (w.row_bound hs hn).trans
    ((N.dimension_le hm).trans (Nat.pow_le_pow_left (Inflated.index_base d s) k))
  have ht := L.degree.trans (Nat.pow_le_pow_left (Inflated.parameter d s) _)
  have he := Size.plus C.two_le_P hr (Size.mul hr ht)
  rw [max_eq_right (Nat.le_add_right _ _)] at he
  exact he

end Job.Seed.Service
end GI.Vector.Affine
