module

public import Isomorphism.LogSquared.LightRAM.Visited
public import Isomorphism.LogSquared.LightRAM.Encode

@[expose] public section

/-! # Describe the native entrance to a weighted light call -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead
open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module GI.Position.BudgetTest

structure Root (t : ℕ) where
  G : Type
  [groupG : Group G]
  [decG : DecidableEq G]
  [finiteG : Finite G]
  ι : Type
  [decLabels : DecidableEq ι]
  P : Type
  [points : Fintype P]
  [decPoints : DecidableEq P]
  F : Type
  [fieldF : Field F]
  [finiteF : Finite F]
  [decF : DecidableEq F]
  p : ℕ
  [prime : Fact p.Prime]
  [base : Algebra (ZMod p) F]
  k : ℕ
  e : Basis (Fin k) (ZMod p) F
  b : ℕ
  v : P ≃ Fin b
  N : Node.{0} G ι P F t
  s : Scales
  hd : 5 ≤ s.d
  hg : Gamma s.d N.initialGroup
  hD : N.degree ≤ s.d^10
  hp : N.degree ≤ 2^t
  ht : 0 < t
  limit : t ≤ 100000*s.r^2
  hi : Function.Injective N.R.domain.anchor
  regular : Anchored N.R.domain
  faithful : Function.Injective (GI.Position.Batches.Context.coeffAction F N.C N.V)
  ordered : N.R.domain.points.map v = List.finRange b

namespace Root
attribute [instance] groupG decG finiteG decLabels points decPoints fieldF finiteF decF prime base

variable {t : ℕ} (r : Root t) (aux : Solver)

abbrev act := EqualizerRAM.actual r.N.R r.v
abbrev amb := EqualizerRAM.ambient r.N.R r.v
abbrev tail := EqualizerRAM.back r.N.R.domain r.v
abbrev board : Cover.Board := { X := r.N.X, d := r.N.R.positionsDomain }
abbrev perm := r.board.rank.permCongrHom.toMonoidHom.comp r.N.initialAction.toPerm
abbrev probes := (FrameRows.tape r.e r.N.n).tests
abbrev row (v : r.N.V) := Elimination.row r.probes (r.N.b.equivFun v)
abbrev coefficient (j : Fin r.N.m) (k : Fin r.N.n) :=
  MulOpposite.op (r.N.a j) • r.N.b k

abbrev output :=
  Pullback.reply r.act ((Vector.initial r.N r.s r.hd r.hg r.hD r.hp r.ht r.limit).execute
    r.e (SpanField.extend r.e (aux r.p)) (Operations.ofFieldBasis.{0} r.P r.e)).answer

end Root

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
