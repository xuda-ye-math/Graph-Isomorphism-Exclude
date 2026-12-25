module

public import GIReduce.Auxiliary.SingleExponential.Correction
public import GIReduce.Position.Batches.Ordinary.Projections

@[expose] public section

/-!
# A single span as a two-unit vector problem

The two computed projections have the source and target row spaces as
their images. Postcomposition applies the projective lift and the
original coefficient. Invertible precomposition changes generators of
the image. Padding both matrices to square size avoids a choice of
rank-dependent coordinates and costs one factor of the input dimension.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Span

open GI.Position GI.Position.Batches GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Module MulOpposite Ordinary

universe u w

variable {F : Type w} {V C : Type u} {G X : Type} [Field F] [Group G]
  [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
  [IsScalarTower F Cᵐᵒᵖ V] (q : Input F G X V C)

def postAction : ProjectiveRight F G (End F V) where
  act g := (LinearEquiv.refl F V).arrowCongr (q.D.action.act g)
  act_mul g h := by
    obtain ⟨a,ha⟩ := q.D.action.act_mul g h
    exact ⟨a,fun T => LinearMap.ext fun v => ha (T v)⟩

def postContext : Context F G (End F V) C where
  action := postAction q
  one T := LinearMap.ext fun v => q.D.one (T v)
  commutes g T a := LinearMap.ext fun v => q.D.commutes g (T v) a

def pair : Pair F G (End F V) C (End F V) where
  D := postContext q
  commutes _ _ _ := rfl
  cross _ _ _ := rfl

theorem applied (g : G) (a : Cˣ) (T : End F V) (v : V) :
    (pair q).D.move g a T v = q.D.move g a (T v) := rfl

variable [DecidableEq F]

def problem : PairInput F G X (End F V) C (End F V) where
  letters := q.letters
  action := q.action
  faithful := q.faithful
  gens := q.gens
  top := q.top
  P := pair q
  m := q.m
  n := q.n*q.n
  l := q.n*q.n
  a := q.a
  b := q.b.end.reindex finProdFinEquiv
  c := q.b.end.reindex finProdFinEquiv
  source := projection q.b q.source
  target := projection q.b q.target

theorem preimage (g : G) (a : Cˣ) :
    (∃ R : End F V, (pair q).D.move g a (problem q).source * R = (problem q).target) ↔
      rowSpan F q.target ≤ (rowSpan F q.source).map (q.D.move g a).toLinearMap := by
  constructor
  · rintro ⟨R,hR⟩ y hy
    refine Submodule.mem_map.mpr ⟨_,projection_mem q.b q.source (R y),?_⟩
    exact (LinearMap.congr_fun hR y).trans (projection_fixed q.b q.target hy)
  · intro h
    refine ⟨(q.D.move g a).symm.toLinearMap * (problem q).target,LinearMap.ext fun v => ?_⟩
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp (h (projection_mem q.b q.target v))
    change q.D.move g a w = projection q.b q.target v at he
    change q.D.move g a (projection q.b q.source
      ((q.D.move g a).symm (projection q.b q.target v))) = projection q.b q.target v
    rw [← he,LinearEquiv.symm_apply_apply,projection_fixed q.b _ hw]

theorem image (g : G) (a : Cˣ) :
    (∃ R : End F V, (problem q).target * R = (pair q).D.move g a (problem q).source) ↔
      (rowSpan F q.source).map (q.D.move g a).toLinearMap ≤ rowSpan F q.target := by
  constructor
  · rintro ⟨R,hR⟩ y hy
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
    have he := LinearMap.congr_fun hR v
    change projection q.b q.target (R v) = q.D.move g a (projection q.b q.source v) at he
    rw [projection_fixed q.b _ hv] at he
    exact he ▸ projection_mem q.b q.target (R v)
  · intro h
    refine ⟨(pair q).D.move g a (problem q).source,LinearMap.ext fun v => ?_⟩
    exact projection_fixed q.b _ (h (Submodule.mem_map.mpr
      ⟨_,projection_mem q.b q.source v,rfl⟩))

theorem fixed (g : G) (a : Cˣ) :
    (∃ R : (End F V)ˣ, (pair q).move g a R (problem q).source = (problem q).target) ↔
      (rowSpan F q.source).map (q.D.move g a).toLinearMap = rowSpan F q.target := by
  let : Module.Finite F (End F V) := Module.Finite.of_basis (problem q).b
  simp only [Pair.move_apply]
  rw [right_ideal_iff (F := F),preimage,image]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

theorem exact : (problem q).solutions = q.solutions :=
  Set.ext fun g => exists_congr fun a => fixed q g a

variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)

def finish (r : (problem q).Reply) : Corrected q :=
  corrected q e ⟨r.answer,r.exact.trans (exact q),r.short⟩

theorem finish_answer (r : (problem q).Reply) : (finish q e r).forget.answer = r.answer :=
  corrected_exact _ _ _

variable [Fintype X] [DecidableEq X] [DecidableEq G]

def run (solve : 0 < (problem q).n → (problem q).Reply) : Corrected q :=
  if h : rowRank q q.source = rowRank q q.target then
    if hs : rowRank q q.source = 0 then zero q hs (h.symm.trans hs)
    else
      have hp := (Nat.pos_of_ne_zero hs).trans_le (rank_le q q.source)
      finish q e (solve (Nat.mul_pos hp hp))
  else unequal q h

end GI.Auxiliary.SingleExponential.Span
