module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Labels

@[expose] public section

/-!
# The higher-layer equation on permutation labels

The quotient of the lift group changes neither the internal group
nor the target. This transfers both necessary restrictions and full
success without any order bound on the two matrix groups.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite

variable {w : Site} (t : w.Prepared) (r : t.Ready)
    (i : ℕ) (h : t.equation.claim r (i+1))

theorem matched_iff (a : t.Labels) (v : (t.equation.stage r i).motions) :
    (t.equation.matched r i h).valid a v ↔
      (t.firstOnLabels r).allows (t.route.cut.relabel a) ((t.equation.stage r i).P v) ∧
      (t.secondOnLabels r).allows (t.route.cut.relabel a) ((t.equation.stage r i).B v) :=
  and_congr (t.first_iff r a _).symm (t.second_iff r a _).symm

theorem matched_constant (a b : t.Labels) (e : t.route.cut.relabel a = t.route.cut.relabel b)
    (v : (t.equation.stage r i).motions) :
    (t.equation.matched r i h).valid a v ↔ (t.equation.matched r i h).valid b v := by
  rw [t.matched_iff r i h a,t.matched_iff r i h b,e]

def motion := (t.equation.matched r i h).descend t.route.cut.relabel t.selected
  t.selected_label (t.matched_constant r i h)

abbrev layerGoal : Set w.x.K := {a | (t.motion r i h).exact (t.equation.adjusted r i h) a}

theorem layer_iff (a : t.Labels) :
    t.route.cut.relabel a ∈ t.layerGoal r i h ↔
      (t.equation.matched r i h).exact (t.equation.adjusted r i h) a :=
  (t.equation.matched r i h).descend_exact t.route.cut.relabel t.selected t.selected_label
    (t.matched_constant r i h) _ a

theorem layer_keeps : w.goal ⊆ t.layerGoal r i h := by
  intro g hg
  obtain ⟨a,rfl⟩ := t.route.cut.onto g
  have ha : a ∈ t.route.answer := by rw [t.labels]; exact hg
  exact (t.layer_iff r i h a).mpr (t.equation.required r i h a ha)

theorem layer_all : t.layerGoal r i h = Set.univ ↔ t.equation.claim r (i+2) := by
  constructor
  · intro all a
    exact (t.equation.next_iff r i h a).mpr
      ((t.layer_iff r i h a).mp (all.symm ▸ Set.mem_univ _))
  intro all
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨a,rfl⟩ := t.route.cut.onto g
  exact (t.layer_iff r i h a).mpr ((t.equation.next_iff r i h a).mp (all a))

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
