module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Abelian.Types.Ordinary.Prices
public import GIReduce.Bound.Height.Equations.Potential

@[expose] public section

/-!
# Both kinds of principal children have a strict potential drop

Use the actual terminal witness of the supporting slot, before any
later restriction of the top. The argument works in the original
scope and in either side of a two-copy scope.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Abelian.Preliminary

open GI.Height GI.Tasks

attribute [local instance] typeFintype

private theorem priced {I : Type} [Fintype I] (K : I → Type) [∀ a, Group (K a)]
    [∀ a, Finite (K a)] (size : I → ℕ) (i : I) {u : Internal d} (R : Ordinary.Frame u)
    (h₀ : ∀ a, 0 ≤ potential (K a))
    (hp : ∀ a, potential (K a) + 1 ≤ R.taskPotential) :
    (∀ a, GI.Tasks.Label.Step ⟨.vector,potential (K a),size a⟩ R.taskLabel) ∧
      GI.Tasks.Label.Step (label K) R.taskLabel := by
  have he : peak K + 1 ≤ R.taskPotential :=
    le_sub_iff_add_le.mp (peak_le K ((h₀ i).trans (le_sub_iff_add_le.mpr (hp i)))
      (fun a _ => le_sub_iff_add_le.mpr (hp a)))
  have ht : (1:ℝ)/2^15 ≤ 1 := by norm_num
  exact ⟨fun a => ⟨h₀ a,(add_le_add le_rfl ht).trans (hp a)⟩,
    peak_nonneg K,(add_le_add le_rfl ht).trans he⟩

include ha in
theorem principal_steps {u : Internal d} (R : Ordinary.Frame u)
    (hp : ∀ a, potential (q.TypeGroup F a) + 1 ≤ R.taskPotential) :
    (∀ a, GI.Tasks.Label.Step (q.typeLabel F a) R.taskLabel) ∧
      GI.Tasks.Label.Step (q.preliminaryLabel F) R.taskLabel := by
  exact priced (q.TypeGroup F) degree (q.baseType F) R (q.type_potential F ha) hp

end GI.Faithful.Ordinary.Elementary.Task

namespace GI.Faithful.Ordinary.Frame.Equation

open GI.Faithful.Ordinary.Elementary GI.Abelian.Types GI.Height GI.Tasks
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    (x : F.Equation hd k) (hx : x.Inside)
    (models : GI.CFSG.Factors) (outer : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

include hx models outer in
theorem linear_steps :
    (∀ a, Label.Step (x.source.request.task.typeLabel F a) F.taskLabel) ∧
      Label.Step (x.source.request.task.preliminaryLabel F) F.taskLabel :=
  x.source.request.task.principal_steps F x.live F fun a =>
    x.price hx models outer a (x.source.request.task.type_nontrivial F x.live a)

include models outer in
theorem linear_copy_steps (z : GeneratorCoset F.Fiber) (y : (F.originalFrame z).Equation hd k)
    (hy : y.Inside) :
    (∀ a, Label.Step (y.source.request.task.typeLabel (F.originalFrame z) a) F.taskLabel) ∧
      Label.Step (y.source.request.task.preliminaryLabel (F.originalFrame z)) F.taskLabel :=
  y.source.request.task.principal_steps (F.originalFrame z) y.live F fun a =>
    (y.price hy models outer a (y.source.request.task.type_nontrivial _ y.live a)).trans
      (F.original_potential z)

end GI.Faithful.Ordinary.Frame.Equation
