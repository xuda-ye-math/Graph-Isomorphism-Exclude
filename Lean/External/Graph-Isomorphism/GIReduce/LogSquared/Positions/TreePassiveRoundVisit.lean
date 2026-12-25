module

public import GIReduce.LogSquared.Positions.TreePassiveRoundGapInvariant

@[expose] public section

/-!
# The residual event determines all local data at a fixed radius multiplier
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

structure PanelKit (p : ℕ) [Fact p.Prime] where
  main : CFSG
  covers : CoverFacts
  polar : PolarFacts
  work : PanelWork p

variable (K : PanelKit p) (v : Instance p Y z)
    (g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t)

abbrev PanelKit.engine (ℓ : ℕ) : Engine (panelEncoding p ℓ) (pairRate 1) :=
  screenEngine (panelEngine K.main K.covers K.polar K.work ℓ)

structure Visit (ℓ t W j a : ℕ) (v : Instance p Y z)
    (g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t) : Prop where
  positive : 0 < v.d
  large : z.M < v.active
  selected : g.sub.group = (K.work v positive).1.selected v g.c
  solvable : Group.IsSolvable (perm v.q.incl).toPerm.range
  round : InRound t (pairRate 1) W j v.P
  prime : v.P.inPrime p
  axes : ∀ i, Small ℓ (v.P.T i)
  window : Window z ℓ
  fits : z.r ≤ a*z.t^8
  cutoff : v.area.sqrt + 1 ≤ z.M

variable {K v g} (u : Visit K ℓ t W j a v g)

def Visit.state : PanelState p ℓ v.P :=
  ⟨u.prime,u.axes,u.window,a,u.fits,u.cutoff⟩

def Visit.input : Instance p Y z :=
  let L := K.work v u.positive
  v.residualInput g (L.1.forTask v L.2 g u.selected)

def Visit.bases : Bases u.input :=
  let D := (K.work v u.positive).1
  ⟨D.U.e,D.U.m,D.U.n,D.U.field,D.U.coeff,D.U.space⟩

include u in
theorem Visit.solvable_input : Group.IsSolvable (perm u.input.q.incl).toPerm.range :=
  letI := u.solvable
  Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective (v.residual_image g))

theorem Visit.gap : Gap (named u.input.P.L u.input.q.incl) ⊤ z.t :=
  letI := u.solvable_input
  absolute (named u.input.P.L u.input.q.incl) z.t (perm u.input.q.incl).toPerm (v.residual_gap g)

def Visit.change : Change u.input a ℓ :=
  letI := u.solvable_input
  panelChange u.input K.main K.covers K.polar u.state u.gap u.bases

end Passive

end Mixed
end GI.LogSquared.Positions
end

