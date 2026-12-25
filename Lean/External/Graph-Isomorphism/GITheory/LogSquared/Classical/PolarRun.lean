module

public import GITheory.LogSquared.Classical.PolarResult

@[expose] public section

/-!
# A fixed-flag scan computes vectors on short orbits
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.FiniteAlgebra Natural
variable [Finite F] [Finite W]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [DecidableEq F]
    (l : Dual (ZMod p) F) (r : List (F × F))
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

open Submodule
attribute [local instance] finiteAut
variable [FiniteDimensional K M] [Nontrivial M] [DecidableEq M]
    (ρ : ProjectiveRight K (omegaGroup Q) M)
    (hl : l 1 = 1) (hp : (p : K) ≠ 0)
    (hall : ∀ a, a ≠ 0 → a ∈ r) (hn : ∀ a ∈ r, a ≠ 0)

include hl hp hall hn

theorem run_step {V : Type u} [AddCommGroup V] [Module F V] [Finite V] {R : QuadraticForm F V}
    (A : Frame Q R) (hc : Counted A) (hq : Q.polarBilin.Nondegenerate)
    (hr : R.polarBilin.Nondegenerate) (hm : 20 ≤ finrank F W) (D : Plane R)
    (tail : Schedule F D.tail)
    (ih : ∀ (U : Submodule K M) (_ : Nontrivial U) (σ : ProjectiveRight K (omegaGroup D.tail) U)
      (t : List U), Spans K t → Result (Nat.card F) σ (scan (tail.rows l r σ) t))
    {s : List M} (hs : Spans K s) :
    Result (Nat.card F) ρ (scan ((Schedule.next A hc hq hr hm D tail).rows l r ρ) s) := by
  have hv := hc.dim
  let _ := Fintype.ofFinite V
  let _ := Module.compHom V (algebraMap (ZMod p) F)
  let _ : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let B := A.heads hq (by omega)
  let C := chart D hr (by omega)
  let j := A.H.comp (extend D)
  rw [rows_next,scan]
  cases he : (batch l r A hc hq hr hm D ρ).find? (hit s) with
  | none =>
    have hk := tests_none ρ B D C l r hl hp hr (by omega) hall hs he
    exact inactive_list ρ hs hq (erases_of_quiet A hq (by omega) hr (by omega) (by omega) hk)
  | some a =>
    obtain ⟨U,hU,hu,hj,t,ht,hs'⟩ := tests_some ρ B D C l r hl hp hr (by omega) hn hs he
    let σ := restrict ρ j U hj
    have related := tail.related l r (ρ.comap j) σ U.subtype (fun _ _ => rfl)
    have hh := scan_natural U.subtype U.subtype_injective related t
    have he' := ih U hU σ t ht
    rw [show finrank F V - 2 = finrank F W - 8 by omega] at hu
    change Result _ ρ (scan (tail.rows l r (ρ.comap j)) (s.map a))
    rw [hs',hh]
    exact result_up he' (paid hm (deeper_index A hc hr D) hu)

theorem Schedule.run (S : Schedule F Q) {s : List M} (hs : Spans K s) :
    Result (Nat.card F) ρ (scan (S.rows l r ρ) s) := by
  induction S generalizing M with
  | last h => exact last_list ρ hs h
  | next A hc hq hr hm D tail ih =>
    exact run_step l r ρ hl hp hall hn A hc hq hr hm D tail
      (fun U _ σ _ ht => ih (M := ↥U) σ ht) hs

end GI.LogSquared.Classical.Polar
