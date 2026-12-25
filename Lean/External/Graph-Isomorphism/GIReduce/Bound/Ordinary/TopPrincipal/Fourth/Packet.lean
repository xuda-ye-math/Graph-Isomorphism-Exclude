module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Engine
public import GIReduce.Bound.Ordinary.Elementary.Allowance

@[expose] public section

/-!
# Packet size for fourth-power coordinates

A factor of a permutation source has dimension at most the square
of the original degree. This sharper bound on the dimension pays
for every coordinate with the existing perfect matching allowance.
-/

namespace GI.Faithful.Ordinary.TopPrincipal.Fourth

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {d p a b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {hd : 5 ≤ d}
    (hz : N.Bounds (j.single hd).measure) (hm : N.dimension ≤ j.measure^2)
    (E : Engine N b) (x : N.VectorPair)

include hz in
theorem wide : N.Bounds (j.measure^44) := by
  have h : (j.single hd).measure ≤ j.measure^44 :=
    (j.single_size hd).trans (Nat.pow_le_pow_right ((by decide : 1 ≤ 16).trans
      j.min_measure) (by decide))
  exact ⟨hz.large.trans h,hz.characteristic,hz.degree.trans (Nat.pow_le_pow_left h _),
    hz.width.trans (Nat.pow_le_pow_left h _),hz.points.trans (Nat.pow_le_pow_left h _),
    hz.gens.trans (Nat.pow_le_pow_left h _)⟩

include hm in
theorem small : N.SmallTable (j.measure^44) (E.input x) := by
  refine ⟨?_,E.short x⟩
  apply E.chart.small.trans
  apply (Nat.pow_le_pow_left hm 132).trans
  rw [← pow_mul,← pow_mul]

set_option exponentiation.threshold 1536 in
theorem extent (a : ℕ) : (j.measure^44)^12 ≤
    (Matching.extent a).eval (Scales.mk d).P j.measure := by
  rw [Matching.extent]
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  apply le_trans _ (Nat.le_add_right _ _)
  rw [Monomial.eval,pow_zero,one_mul,← pow_mul]
  have h : 44*12 ≤ Matching.spread := by decide
  exact Nat.pow_le_pow_right ((by decide : 1 ≤ 16).trans j.min_measure) h

variable [DecidableEq P] (hg : GammaHat d N.G) {F : Frame j}
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog) {q : Rules} {r : Rates}
    (H : Matching.Support q r (Matching.extent a) j)

include hz hm in
theorem measure (a : ℕ) : (E.input x).measure (N.available hg) ≤
    (Matching.packet (Matching.extent a)).eval (Scales.mk d).P j.measure := by
  rw [Matching.packet_eval]
  exact ((small hm E x).measure (wide hz) hg).trans (Nat.pow_le_pow_left (extent a) _)

include hz hm ht H in
theorem limits : Table.Limits F q r (N.available hg) (E.input x) := by
  have hw := measure hz hm E x hg a
  refine ⟨?_,?_,?_,fun h => (ht.trans h.le).trans (Nat.zero_le _)⟩
  · apply le_trans _ H.bits
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hw) _
  · have hs : F.topLog ≤ F.scale := by unfold Frame.scale; omega
    exact (ht.trans hs).trans (Nat.le_mul_of_pos_right _
      (q.ambient.pos (Scales.mk d).P_pos (Nat.succ_pos _)))
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos F.maxLog))
    apply le_trans _ H.degree
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
    rw [Matching.logs,Monomial.eval,pow_one]
    exact (Matching.packet (Matching.extent a)).log_substitute _ hw

end GI.Faithful.Ordinary.TopPrincipal.Fourth
