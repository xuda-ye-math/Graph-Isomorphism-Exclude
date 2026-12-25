module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Nonprincipal.Center
public import GIReduce.Bound.Ordinary.Nonprincipal.Cover
public import GIReduce.Bound.Ordinary.Nonprincipal.Auxiliary

@[expose] public section

/-!
# Preliminary computation on the orbit chart

The denoted center budget and semantic correctness use the
transported row family. The algorithm itself takes only the
computed chart and its input lists.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful GI.Height Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq H] [DecidableEq I]
    {n : ℕ} {C : Chart H Q I n} {G : Type*} [Group G]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)] [Fintype I]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    (h : C.Valid q π e) (m : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))

structure CenterBound (Z : Subgroup G) (π : G →* Q) (b : ℕ) : Prop where
  normal : Z.Normal
  abelian : IsMulCommutative Z
  top : Z ≤ π.ker
  bound : Nat.clog 2 (Nat.card Z) ≤ b

include h m equiv in
theorem Valid.center_control (main : GI.CFSG.Factors) {v : I → ℕ}
    (p : ∀ i, Admissible (K i) (v i)) :
    CenterBound (C.denotedCenter q) π (total v) := by
  obtain ⟨hn,hc,hk⟩ := h.center_structure m equiv
  exact ⟨hn,hc,hk,h.center_bound m equiv main p⟩

end GI.Abelian.Preliminary.Cover.Chart

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Abelian.Preliminary

def orbitCenter := (q.orbitPresentation F w).denotedCenter (q.orbitInterpret F w hn)

include ha in
theorem orbitCenter_bound (models : GI.CFSG.Factors) :
    GI.Abelian.Preliminary.Cover.Chart.CenterBound (q.orbitCenter F w hn)
      (q.orbitStructure F w hn).top (q.orbitMass F w) :=
  (q.orbitPresentation_valid F w hn).center_control (K := q.OrbitFamily F w)
    (q.orbit_moves F w hn) (q.orbit_uniform F w hn) models
    (v := q.orbitWeight F w) (q.orbit_admissible F w hn ha)

variable (r : q.OrbitQuestion F w)

def orbitScript :=
  (q.orbitPresentation F w).run (q.orbitPresentation F w).computed r (q.orbitLifts F w r)

theorem orbitScript_spec (hr : q.OrbitDirect F w hn r) :
    Spec r (q.orbitInterpret F w hn) (q.orbitCenter F w hn) (q.orbitScript F w r) :=
  (q.orbitPresentation_valid F w hn).run_spec (K := q.OrbitFamily F w)
    (q.orbit_moves F w hn) (q.orbit_uniform F w hn) r (q.orbitLifts F w r)
    (q.orbit_full F w hn r) hr

end GI.Faithful.Ordinary.Elementary.Task
