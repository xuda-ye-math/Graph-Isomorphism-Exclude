module

public import GITheory.LogSquared.Classical.PolarTransit
public import GITheory.LogSquared.Classical.PolarDual

@[expose] public section

/-!
# Transitivity on ordered hyperbolic pairs
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

variable {N : Subgroup (omegaGroup Q)}

theorem isometry (g : omegaGroup Q) (x : W) : Q (g.val x) = Q x :=
  (mem_group _ _).mp (Subgroup.commutator_le_self _ g.property) _

theorem polar_eq (g : omegaGroup Q) (x y : W) :
    polar Q (g.val x) (g.val y) = polar Q x y := by
  simp only [polar,← map_add,isometry]

def moved (P : Plane Q) (g : omegaGroup Q) : Plane Q :=
  ⟨g.val P.u,g.val P.v,(isometry g _).trans P.left,(isometry g _).trans P.right,
    (polar_eq g _ _).trans P.dual⟩

theorem pull_mem (P D : Plane Q) (g : omegaGroup Q)
    (hu : g.val P.u = D.u) (hv : g.val P.v = D.v) {w : W} (hw : g.val w ∈ D.rest) :
    w ∈ P.rest := by
  rw [D.mem_rest,← hu,← hv,polar_eq,polar_eq] at hw
  exact (P.mem_rest w).mpr hw

variable [Finite F] [Finite W] (hq : Q.polarBilin.Nondegenerate)
    (hd : 7 ≤ Module.finrank F W) (hn : Erases N)
include hq hd hn

theorem pairs (P D : Plane Q) :
    ∃ g ∈ N, g.val P.u = D.u ∧ g.val P.v = D.v := by
  obtain ⟨k,hk,he⟩ := head_transitive hq hd hn P D
  have hu : polar Q D.u (k.val P.v) = 1 := by rw [← he,polar_eq,P.dual]
  obtain ⟨c,hc⟩ := as_partner D hq hd one_ne_zero ((isometry k _).trans P.right) hu
  rw [one_smul] at hc
  let a := slide D hq hd c
  refine ⟨a⁻¹*k,N.mul_mem (N.inv_mem (hn D c a (isRow_slide D hq hd c))) hk,?_,?_⟩
  · change a.val.symm (k.val P.u) = _
    rw [he]
    exact a.val.symm_apply_eq.mpr (slide_u D hq hd c).symm
  exact (congrArg a.val.symm hc).trans (a.val.symm_apply_apply _)

end GI.LogSquared.Classical.Polar
