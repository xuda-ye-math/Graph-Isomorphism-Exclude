module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Live

@[expose] public section

/-!
# Projected questions and final common-space data

A successful common-space exit retains the entire last record and
the target operator. A failure on one side needs only the target
vector and the replacement coefficient basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Board

variable (q : Board)

def question (y : q.V) {D : Subalgebra q.F q.M} (e : IndexedBasis q.F D) :=
  Double.join (q.vec y) (columns e.2 (rowEndBasis q.b) D.val)

def result : q.Report → Bits
  | .empty _ => [false,false]
  | .left t => [false,true] ++ q.question t.target t.basis
  | .right t => [true,false] ++ q.question t.target t.basis
  | .common t => [true,true] ++ Double.join (q.snapshot t.toState) (q.op t.value.val.val)

def wire : q.Place → Bits
  | .inl R => [false] ++ q.snapshot R
  | .inr z => [true] ++ q.result z

variable (R : q.Current)

theorem left_exit {t} (ht : q.trialL R = Stage.Trial.proper t) :
    q.wire (q.step R) = [true,false,true] ++ q.question R.target (q.second R) := by
  unfold step State.round
  dsimp only
  split
  · rfl
  · next u hu => exact absurd (ht.symm.trans hu) (by simp)

theorem right_exit {u} (hu : q.trialL R = Stage.Trial.pass u)
    {t} (ht : q.trialR R = Stage.Trial.proper t) :
    q.wire (q.step R) = [true,true,false] ++ q.question R.target (q.first R) := by
  unfold step State.round
  dsimp only
  split
  · next _ e => exact absurd (hu.symm.trans e) (by simp)
  split
  · rfl
  · next _ e => exact absurd (ht.symm.trans e) (by simp)

theorem moving {u v} (hu : q.trialL R = Stage.Trial.pass u)
    (hv : q.trialR R = Stage.Trial.pass v) :
    q.wire (q.step R) = [false] ++ q.snapshot (R.advance q.b q.a.2 q.c.2 u v) := by
  unfold step State.round
  dsimp only
  split
  · next _ e => exact absurd (hu.symm.trans e) (by simp)
  next _ e =>
    obtain rfl := Stage.Trial.pass.inj (hu.symm.trans e)
    split
    · next _ f => exact absurd (hv.symm.trans f) (by simp)
    next _ f =>
      obtain rfl := Stage.Trial.pass.inj (hv.symm.trans f)
      rfl

abbrev seek := GI.FiniteAlgebra.cyclicUnit q.d (q.first R).2 (axes q.b) q.x R.target

theorem reject (hs : R.stage.Stable) (h : q.seek R = none) :
    q.result (R.finish q.d q.b q.a.2 hs) = [false,false] := by
  unfold State.finish
  dsimp only
  split
  · rfl
  next _ e => exact absurd (h.symm.trans e) (by simp)

theorem common (hs : R.stage.Stable) {u} (h : q.seek R = some u) :
    q.result (R.finish q.d q.b q.a.2 hs) =
      [true,true] ++ Double.join (q.snapshot R) (q.op u.val.val) := by
  unfold State.finish
  dsimp only
  split
  · next e => exact absurd (h.symm.trans e) (by simp)
  next _ e =>
    obtain rfl := Option.some.inj (h.symm.trans e)
    rfl

end Board

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
