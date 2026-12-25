module

public import GIMachine.First.Direct.Access
public import GIMachine.First.Affine.Chart.Seed.Result
public import GIMachine.First.Affine.Chart.Orbit.Representatives

@[expose] public section

/-!
# Selecting the simple component and deciding the order cutoff

The search needs the lower and upper lists, the ambient action and
the given scale. Its output keeps the precise seed, normal closure
and representative order selected by the original procedure.
-/

namespace GI.RAM.First.Direct.Coordinate

open Formula GI.Tables GI.Tables.Fixed.Joint

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}
    {w : ∀ i, (u i).Seed} {a : ℕ}

theorem selected (h : Given Γ u) : Seeded Γ u (fun i => (u i).seed) := by
  obtain ⟨marker,root⟩ := Affine.Chart.Seed.sectionSeed u h.size
    (h.read _ h.lower) (h.read _ h.upper)
  exact ⟨marker,root,Affine.Chart.Orbit.sectionReps u _ h.size marker root (h.read _ h.ambient)⟩

theorem test (a : ℕ) (h : Given Γ u) (hs : Seeded Γ u w)
    (scale : Num Γ (fun i => (Scales.mk (d i)).P)) :
    Num Γ (fun i => Image.bit ((w i).order ≤ (Scales.mk (d i)).P ^ Simple.sparseExponent a 0)) :=
  Affine.Chart.Seed.sectionTest u w h.size
    (Affine.Chart.Seed.relations u (h.read _ h.lower)) hs.root
    (Cap.fixed_power scale (Simple.sparseExponent a 0))

theorem order (h : Given Γ u) (hs : Seeded Γ u w)
    (scale : Num Γ (fun i => (Scales.mk (d i)).P))
    (ho : ∀ i, (w i).order ≤ (Scales.mk (d i)).P ^ Simple.sparseExponent a 0) :
    Num Γ (fun i => (w i).order) :=
  Affine.Chart.Seed.sectionOrder u w h.size
    (Affine.Chart.Seed.relations u (h.read _ h.lower)) hs.root
    (Cap.fixed_power scale (Simple.sparseExponent a 0)) ho

end GI.RAM.First.Direct.Coordinate
