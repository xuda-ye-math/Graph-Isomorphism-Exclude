module

public import Isomorphism.SingleExponential.Auxiliary.History.Advance

@[expose] public section

/-!
# Restriction by a forced subspace motion

If the unit search succeeds, its value fixes both translates for
the next projections. The resulting common algebra is a strict
subalgebra, and restoring its spans preserves that strict bound.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Equation

structure Forced (k : Equation) (x : k.Current) where
  l : List k.M
  m : List k.M
  necessary : k.R.Forces k.A k.B x.1 x.2.target (rowSpan k.F l) (rowSpan k.F m)
  proper : ¬ x.1 ≤ preserving k.M (rowSpan k.F l)

namespace Forced

variable {k : Equation} {x : k.Current} (s : k.Forced x)

abbrev choose := Window.choose k.f.common x.2.rows s.l s.m k.d
abbrev D := Window.stabilizer x.1 (rowSpan k.F s.l)
abbrev rows := Window.subalgebra k.f.common x.2.rows s.l
abbrev shrink := x.2.shrink k.d s.l s.m s.necessary s.proper
abbrev restart := s.shrink.finish k.d

theorem strict : s.D < x.1 := Window.proper _ _ s.proper

theorem absent (h : s.choose = none) : ∃ he, s.restart = .empty he := by
  unfold restart shrink Record.shrink
  split
  · refine ⟨x.2.exact.trans (Forces.reject s.necessary ?_),rfl⟩
    intro hp
    have hh := (Window.choose_iff k.f.common x.2.rows s.l s.m k.d).mpr hp
    rw [show Window.choose k.f.common x.2.rows s.l s.m k.d = none from h] at hh
    contradiction
  next z hz => exact absurd (h.symm.trans hz) (by simp)

variable (u : x.1ˣ) (h : s.choose = some u)

def impose : k.Request where
  C := s.D
  D := s.D
  a := s.rows
  b := s.rows
  y := Window.embed u
  z := x.2.target * (Window.embed u)⁻¹
  u := x.2.target
  exact := x.2.exact.trans (Forces.both s.necessary x.2.inside
    (d := Window.embed u) u.val.property (Window.chosen _ _ _ _ _ h))

abbrev update (v : (s.impose u h).Pair) : k.Current :=
  let a := v.1
  let b := v.2
  let hs := b.as_left
  ⟨s.D,s.rows,(s.impose u h).target v,new_target a.shift hs.2,
    (s.impose u h).exact.trans (recenter k.f.support k.g.support a.identity hs.1 a.shift hs.2),
    a.lifts,b.lifts,a.order,b.order⟩

theorem failed (b : k.Bad) (hb : (s.impose u h).solve = .inl b) :
    s.restart = .proper b := by
  unfold restart shrink Record.shrink
  split
  · next hz => exact absurd (h.symm.trans hz) (by simp)
  next z hz =>
    obtain rfl := Option.some.inj (hz.symm.trans h)
    dsimp only
    rw [show Regular.probe k.f k.g k.T k.d s.rows s.rows (Window.embed z)
      (x.2.target * (Window.embed z)⁻¹) x.2.target (s.impose z h).exact = _ from hb]
    rfl

variable (v : (s.impose u h).Pair) (hv : (s.impose u h).solve = .inr v)
include hv

theorem success : s.shrink =
    .smaller s.D s.strict (s.update u h v).2 := by
  unfold shrink Record.shrink
  split
  · next hz => exact absurd (h.symm.trans hz) (by simp)
  next z hz =>
    obtain rfl := Option.some.inj (hz.symm.trans h)
    dsimp only
    rw [show Regular.probe k.f k.g k.T k.d s.rows s.rows (Window.embed z)
      (x.2.target * (Window.embed z)⁻¹) x.2.target (s.impose z h).exact = _ from hv]
    rfl

theorem missed (b : k.Bad) (hb : k.restore (s.update u h v) = .inl b) :
    s.restart = .proper b := by
  rw [restart,s.success u h v hv,Record.Descent.finish]
  dsimp only
  rw [show ((s.update u h v).2.solve k.d).answer = _ from hb]

theorem restored (y : {a : k.Ready // a.1 ≤ (s.update u h v).1})
    (hy : k.restore (s.update u h v) = .inr y) :
    s.restart = .smaller y.val (lt_of_le_of_lt y.property s.strict) := by
  rw [restart,s.success u h v hv,Record.Descent.finish]
  dsimp only
  rw [show ((s.update u h v).2.solve k.d).answer = _ from hy]

end Forced
end Equation

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
