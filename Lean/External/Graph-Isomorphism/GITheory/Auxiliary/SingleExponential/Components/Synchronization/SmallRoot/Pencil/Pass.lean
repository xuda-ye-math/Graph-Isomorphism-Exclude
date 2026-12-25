module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Fiber
public import GITheory.Auxiliary.SingleExponential.Operators.Table
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Intertwine

@[expose] public section

/-!
# Every genuine comparison passes at every occurrence
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open Ideals Module
open GI.Auxiliary.Residue GI.FiniteAlgebra
open Aggregate Arrows
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber


scoped instance argumentModule {F C : Type} [Field F] [Ring C] [Algebra F C] [IsSimpleRing C]
    {k : ℕ} (V : Fin k → Submodule (Subalgebra.center F C) C) :
    Module (Subalgebra.center F C) (Subalgebra.center F C × (∀ j, V j)) := inferInstance

private theorem moves {K C H D : Type} [Field K] [Ring C] [Algebra K C] [Group H]
    [AddCommGroup D] [Module K D] (J : Rule K H D C C)
    (t : D) (ht : ∀ g, J.action.act g t = t)
    (x y : D →ₗ[K] C) (g : H) (u : Cˣ)
    (h : ∀ v, x v * u.val = u.val * y (J.action.act g v)) :
    (J.anchor t ht).move g u x = y :=
  (Operators.Pencil.equation Coefficients.constant (Semi.ofLinear J.action) t ht x y g u).mpr h

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s k : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center}
    {m : ℕ} {α : RightAction G (Fin m)} {o : Fin m} {t : Fin m → G}

variable (L : Place (vertex P R d).motion i α o t)
    (T : Fiber A i ((vertex P R d).labels.stabilizer i) k) (B : Pencils A s)

variable [Finite F] [∀ j : (vertex P R d).Center, IsSimpleRing (Corner j)]

variable (Q : Question (baseAnchor L T B)) {a b : (vertex P R d).Center}
    {g : G} {p r : Wˣ}

theorem accept_source (h : Pass P R x x g p r)
    (u : Occurrence (vertex P R d).labels i t a)
    (e : (vertex P R d).labels.act a g = b) :
    Accepted L Q (source T B t) (source T B t) u e
      ((vertex P R d).correction a (allowed d h)) := by
  obtain ⟨j,rfl⟩ := u
  subst b
  obtain ⟨v,hv⟩ := L.forward ⟨j,rfl⟩ (g := g) rfl
    ((vertex P R d).correction _ (allowed d h))
  refine ⟨v,hv,Q.retain (moves _ _ _ _ _ _ _ ?_)⟩
  apply (L.fiber T).source_pass B L.fixes (t j) g (t (α.act j g))
    (L.name j g) (L.relation j g) (L.home j g) _ v hv
  intro l
  rw [eqUnit_congr (F := F) _ (fun k => (vertex P R d).correction k (allowed d h))]
  exact A.source h _

theorem accept_target (h : Pass P R x y g p r)
    (u : Occurrence (vertex P R d).labels i t a)
    (e : (vertex P R d).labels.act a g = b) :
    Accepted L Q (source T B t) (target T B t) u e
      ((vertex P R d).correction a (allowed d h)) := by
  obtain ⟨j,rfl⟩ := u
  subst b
  obtain ⟨v,hv⟩ := L.forward ⟨j,rfl⟩ (g := g) rfl
    ((vertex P R d).correction _ (allowed d h))
  refine ⟨v,hv,Q.retain (moves _ _ _ _ _ _ _ ?_)⟩
  apply (L.fiber T).target_pass B L.fixes (t j) g (t (α.act j g))
    (L.name j g) (L.relation j g) (L.home j g) _ v hv
  intro l
  rw [eqUnit_congr (F := F) _ (fun k => (vertex P R d).correction k (allowed d h))]
  exact A.target h _

theorem keep :
    solutions P R x y ⊆ L.chart.joint (baseAnchor L T B).exactTest
      (source T B t) (target T B t) := by
  rintro g ⟨p,r,h⟩
  apply (L.chart.joint_iff ..).mpr
  intro j
  obtain ⟨v,_,hv⟩ := accept_target L T B (baseAnchor L T B).exactTest h ⟨j,rfl⟩ rfl
  exact ⟨v,hv⟩

omit [Finite F] in
theorem base_proper (hk : 0 < k) :
    ∃ j, (baseAnchor L T B).centralizer (source T B t j) ≠ ⊤ := by
  let a : Fin k := ⟨0,hk⟩
  refine ⟨o,fun he => ?_⟩
  obtain ⟨x,hx,hn⟩ := B.nonscalar (T.z a)
  let e : Corner i ≃ₐ[F] Corner (A.c (T.z a)) := eqAlg (F := F) (C := Corner) (T.center a).symm
  obtain ⟨y,rfl⟩ := e.surjective x
  let z : T.block B a := ⟨y,hx⟩
  apply hn
  rw [Subfields.mem_center_map_iff e]
  apply (Subfields.mem_center_map_iff (inner F (T.sources (t o) a)).symm y).mp
  apply Subalgebra.mem_center_iff.mpr
  intro c
  have h : (baseAnchor L T B).right (source T B t o) c =
      (baseAnchor L T B).left (source T B t o) c := he.ge Algebra.mem_top
  have w : T.evaluate B (T.sources (t o)) (T.input B a z) * c =
      c * T.evaluate B (T.sources (t o)) (T.input B a z) :=
    LinearMap.congr_fun h (T.input B a z)
  rw [T.single] at w
  exact w.symm

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
