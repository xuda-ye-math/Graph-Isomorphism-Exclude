module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Offset

@[expose] public section

/-!
# Exact solutions at a fiber

Passing a parent with label `g * τ` means that a single unit passes
at all its children after identifying the common corner.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}

namespace Fiber

variable (T : Fiber A i N k)

def goals (v : Relaxation A s) (τ : G) : Set N :=
  {g | ∃ a, ∀ j, eqUnit (F := F) (T.center j).symm a ∈ v.leaves.T (T.z j) (g.val * τ)}

/-- The adjustment of the unknown unit is independent of the child. -/
theorem goals_iff (v : Relaxation A s) (τ : G) (g : N)
    (h : (vertex P R d).labels.act i g.val = i) {u : (Corner i)ˣ}
    (hu : (vertex P R d).motion.pull h = inner F u) :
    g ∈ T.goals v τ ↔ ∃ a : (Corner i)ˣ, ∀ j,
      eqAlg (F := F) (T.center j).symm
        (a * (conjugator A.rules (T.center j) g.val u *
          offset A.rules (T.center (T.action.act j g)) τ)⁻¹).val ∈ v.K (T.z j) := by
  let r := factor (vertex P R d).motion h u τ
  have test (a : (Corner i)ˣ) (j : Fin k) :
      eqUnit (F := F) (T.center j).symm a ∈ v.leaves.T (T.z j) (g.val * τ) ↔
      eqAlg (F := F) (T.center j).symm
        (a * r * (conjugator A.rules (T.center j) g.val u *
          offset A.rules (T.center (T.action.act j g)) τ)⁻¹).val ∈ v.K (T.z j) :=
    offset_iff v.leaves (T.center j) (T.center (T.action.act j g)) (T.move j g).symm h hu τ a
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a * r, fun j => (test a j).mp (ha j)⟩
  · rintro ⟨a, ha⟩
    refine ⟨a * r⁻¹, fun j => (test _ j).mpr ?_⟩
    rw [inv_mul_cancel_right]
    exact ha j

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
