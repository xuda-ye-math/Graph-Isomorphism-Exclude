module

public import GIReduce.Bound.Height.Routes.Visited
public import GIReduce.Bound.Ordinary.Enlarge.Paths.Transfer

@[expose] public section

/-!
# A common scope for the ordinary and elementary algorithms

Both algorithms operate on short requests with the same semantics.
Pooling changes the four size allowances only. The dispatch board of
the ordinary algorithm and the original underlying questions are
preserved.
-/

namespace GI.Faithful.Ordinary

open GI.Bound

def Rules.pool (c q : Rules) : Rules where
  prices := ⟨c.prices.work.plus q.prices.work,c.prices.calls.plus q.prices.calls,
    c.prices.bits.plus q.prices.bits⟩
  ambient := c.ambient.plus q.ambient
  base := c.base.plus q.base
  index := max c.index q.index

namespace Frame

variable {d a : ℕ} {j : Internal d} {c q t : Rules} {r : Tables.Rates}

structure RulesWithin (j : Internal d) (c q : Rules) : Prop where
  bits : c.prices.bits.eval (Scales.mk d).P j.measure ≤ q.prices.bits.eval (Scales.mk d).P j.measure
  ambient : c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
    q.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
  base : c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1) ≤
    q.base.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)
  index : c.index ≤ q.index

namespace RulesWithin

theorem left (j : Internal d) (c q : Rules) : RulesWithin j c (c.pool q) :=
  let hp := (Scales.mk d).P_pos
  ⟨(Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hp ((by decide : 2 ≤ 16).trans j.min_measure)),
    (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hp (Frame.log_pos j)),
    (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ hp (Frame.log_pos j)),
    le_max_left _ _⟩

theorem right (j : Internal d) (c q : Rules) : RulesWithin j q (c.pool q) :=
  let hp := (Scales.mk d).P_pos
  ⟨(Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hp ((by decide : 2 ≤ 16).trans j.min_measure)),
    (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hp (Frame.log_pos j)),
    (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ hp (Frame.log_pos j)),
    le_max_right _ _⟩

variable (h : RulesWithin j c q)

include h

theorem trans (h' : RulesWithin j q t) : RulesWithin j c t :=
  ⟨h.bits.trans h'.bits,h.ambient.trans h'.ambient,h.base.trans h'.base,h.index.trans h'.index⟩

theorem allowed {F : Frame j} {z : Short d} (hz : F.Allowed c z) : F.Allowed q z :=
  ⟨hz.bits.trans h.bits,hz.top.trans (Nat.mul_le_mul_left _ h.ambient),
    hz.degree.trans (Nat.mul_le_mul_left _ h.base),fun h0 =>
      (hz.index h0).trans (Nat.pow_le_pow_right (by omega) h.index)⟩

theorem resources (U : Stage.Resources a r c j) : Stage.Resources a r q j :=
  ⟨⟨⟨⟨U.support.bits.trans h.bits,U.support.degree.trans h.base⟩,
    ⟨U.more.bits.trans h.bits,U.more.degree.trans h.base⟩,
    ⟨U.further.bits.trans h.bits,U.further.degree.trans h.base⟩,U.reserve_le.trans h.ambient⟩,
    U.capacity.trans h.base⟩,U.exit.trans h.bits⟩

end RulesWithin

def Router.widen (R : Router j a r c) (h : RulesWithin j c q) : Router j a r q :=
  ⟨R.order,R.models,R.tables,R.correct,R.priced,h.resources R.resources⟩

end Frame

end GI.Faithful.Ordinary
