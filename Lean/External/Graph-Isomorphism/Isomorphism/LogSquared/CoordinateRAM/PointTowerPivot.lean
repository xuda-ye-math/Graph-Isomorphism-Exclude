module

public import GIReduce.Algebra.Finite.ExtensionRows.Tower
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-! # Detect pivot coordinates by witnesses vanishing in all preceding positions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
namespace TowerReduction

variable {F V : Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]

theorem project_mem (xs : List V) (c : V →ₗ[F] F) (x : V) :
    x ∈ rowSpan F (projectRows c xs) ↔ x ∈ rowSpan F xs ∧ c x = 0 :=
  projectRows_correct (linearOnSpace_of_linearMap c (rowSpan F xs)) le_rfl x

theorem active (xs : List V) (pre post : List (V →ₗ[F] F)) (c : V →ₗ[F] F)
    (w z : V) (hw : w ∈ rowSpan F xs) (hp : ∀ d ∈ pre, d w = 0) (hc : c w ≠ 0) :
    c (reduceRows xs (pre ++ c :: post) z) = 0 := by
  induction pre generalizing xs z with
  | nil =>
    have h : ¬ rowSpan F xs ≤ c.ker := fun he => hc (LinearMap.mem_ker.mp (he hw))
    have e := ((project_mem xs c _).mp
      (sub_reduceRows (projectRows c xs) post (stripPivot c xs z))).2
    rw [map_sub,strip_kills c xs h,zero_sub,neg_eq_zero] at e
    exact e
  | cons d pre ih =>
    refine ih (projectRows d xs) (stripPivot d xs z) ?_ ?_
    · exact (project_mem xs d w).mpr ⟨hw,hp d (by simp)⟩
    · exact fun a ha => hp a (List.mem_cons_of_mem _ ha)

theorem strip_fixed (c : V →ₗ[F] F) (xs : List V) (z : V) (h : c z = 0) :
    stripPivot c xs z = z := by
  unfold stripPivot
  split
  · rfl
  · simp [h]

theorem normal (xs : List V) (cs : List (V →ₗ[F] F)) (z : V)
    (h : ∀ pre c post, cs = pre ++ c :: post → ∀ w ∈ rowSpan F xs,
      (∀ d ∈ pre, d w = 0) → c w ≠ 0 → c z = 0) :
    reduceRows xs cs z = z := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    have fixed : stripPivot c xs z = z := by
      by_cases hp : rowSpan F xs ≤ c.ker
      · rw [stripPivot,(no_pivot c xs).mpr hp]
        rfl
      obtain ⟨w,hw,he⟩ := Set.not_subset.mp hp
      exact strip_fixed c xs z (h [] c cs rfl w hw (by simp)
        (fun eq => he (LinearMap.mem_ker.mpr eq)))
    rw [reduceRows,LinearMap.comp_apply,fixed]
    apply ih
    intro pre a post he w hw ht
    obtain ⟨m,n⟩ := (project_mem xs c w).mp hw
    exact h (c :: pre) a post (by rw [he]; rfl) w m (by simpa using And.intro n ht)

end TowerReduction
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
