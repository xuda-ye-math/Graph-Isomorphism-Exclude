module

public import GIReduce.Bound.Height.Quotient.Request

@[expose] public section

/-!
# Denominators that preserve the independent slots

A product of local subgroups admits independent lifts modulo the
new denominator. A general normal subgroup can impose diagonal
relations, so only the request construction uses arbitrary slices.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base)

def Bundled : Prop := ∃ A : ∀ i, Subgroup (F.Part i), B.group = F.bundle A

theorem bundled_witness : F.Bundled F.witnessSlice := ⟨_,F.witnessSlice_eq⟩

theorem bundled_part (b : Option Bool) : F.Bundled (F.partSlice b) := ⟨_,F.partSlice_eq b⟩

theorem bundled_residual (k : ℕ) : F.Bundled (F.residualSlice k) := ⟨_,F.residualSlice_eq k⟩

namespace Bundled

variable {F B} (h : F.Bundled B)

include h

theorem full : j.cover.denominator ≤ B.group := by
  obtain ⟨A,hA⟩ := h
  exact (F.bundle_full A).trans hA.ge

theorem inside : B.group ≤ F.kernel := by
  obtain ⟨A,hA⟩ := h
  exact hA.le.trans (F.bundle_inside A)

theorem lifts (k : F.kernel) :
    (∀ a, (F.lift a k).val ∈ B.group) ↔ k.val ∈ B.group := by
  obtain ⟨A,hA⟩ := h
  rw [hA]
  constructor
  · intro hl
    refine (F.bundle_iff A _).mpr (fun i => ?_)
    have hi := (F.bundle_iff A _).mp (hl i) i
    rwa [show F.localMap i (F.lift i k) = F.localMap i k from Subtype.ext (F.same i k)] at hi
  intro hk i
  exact Subgroup.mem_map_of_mem _ (F.lift_family A i _ ((F.bundle_iff A _).mp hk i))

end Bundled

variable (h : F.Bundled B)

def descended (h : F.Bundled B) (i : Fin F.m) : F.kernel →* B.cover.denote :=
  (lower B h.full).comp (F.factor i)

theorem descended_value (a : Fin F.m) (k : F.kernel) :
    B.cover.project (F.lift a k).val = F.descended B h a k :=
  congrArg (lower B h.full) (F.value a k)

theorem descended_separate (k : F.kernel) :
    (∀ i, F.descended B h i k = 1) ↔ B.cover.project k.val = 1 := by
  have eq (x : F.kernel) : B.cover.project x.val = 1 ↔ x.val ∈ B.group :=
    (MonoidHom.mem_ker (f := B.cover.project) (x := x.val)).symm.trans
      (Iff.of_eq (congrArg (fun U => x.val ∈ U) B.cover.ker_project))
  rw [eq,← h.lifts]
  exact forall_congr' fun i =>
    (iff_of_eq (congrArg (· = 1) (F.descended_value B h i k).symm)).trans (eq _)

end GI.Faithful.Ordinary.Frame

