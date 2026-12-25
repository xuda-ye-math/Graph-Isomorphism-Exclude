module

public import GITheory.LogSquared.Classical.PolarRow

@[expose] public section

/-!
# Cross terms for two perpendicular heads
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

variable {x y v w : W} {a b : omegaGroup Q}

namespace IsRow
variable {c g : omegaGroup Q}

theorem cross (ha : IsRow Q x v a) (hb : IsRow Q y w b)
    (hc : IsRow Q x (polar Q v w • y) c)
    (hx : Q x = 0) (hy : Q y = 0) (hxy : polar Q x y = 0)
    (hyv : polar Q y v = 0) (hxw : polar Q x w = 0) (hyw : polar Q y w = 0) :
    ⁅a,b⁆ = c := by
  have e := hb.conj a
  have hw : a.val w = (-polar Q v w) • x + w := by
    simp [ha w,hxw,add_comm]
  rw [ha.fix hxy ((polar_comm Q v y).trans hyv),hw] at e
  have ht := (hc.turn hx hy).sum hb hy
    (by rw [polar_smul_right,polar_comm Q y x,hxy,smul_zero]) hyw
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul]
  exact e.unique ht

theorem diagonal (ha : IsRow Q x v a) (hb : IsRow Q y v b)
    (hc : IsRow Q x (Q v • y) c)
    (hx : Q x = 0) (hy : Q y = 0) (hxy : polar Q x y = 0)
    (hxv : polar Q x v = 0) (hyv : polar Q y v = 0) :
    IsRow Q (x+y) v (c*b*a) := by
  intro z
  change c.val (b.val (a.val z)) = _
  rw [hc,hb,ha]
  simp only [polar_add_right,polar_add_left,polar_smul_right,polar_smul_left,
    polar_comm Q y x,polar_comm Q v x,polar_self,
    QuadraticMap.map_smul,hx,hy,hxy,hxv,hyv,smul_eq_mul]
  module

theorem move (ha : IsRow Q x v a) (hb : IsRow Q y v b)
    (hc : IsRow Q x (Q v • y) c)
    (hx : Q x = 0) (hy : Q y = 0) (hxy : polar Q x y = 0)
    (hxv : polar Q x v = 0) (hyv : polar Q y v = 0)
    (hg : g.val x = x+y) (hv : g.val v = v) : ⁅g,a⁆ = c*b := by
  have e := ha.conj g
  rw [hg,hv] at e
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul]
  exact e.unique (ha.diagonal hb hc hx hy hxy hxv hyv)

end IsRow

end GI.LogSquared.Classical.Polar
