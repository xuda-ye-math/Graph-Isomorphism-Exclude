module

public import GIReduce.Bound.Height.Supported.Generate
public import GIReduce.Bound.Ordinary.Enlarge.Original

@[expose] public section

/-!
# Restoring one supported side inside a correlated coset

Projection and pullback are restricted to the given coset. The
other component and all correlations survive the operation. The
coset lies in the expanded side when computing the correct answer.
Compression remains valid on all answer traces.
-/

noncomputable section

namespace GI.Faithful.Linked.Presented.Late

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {Φ : ℝ} (L : x.Late Φ)
    {Y : Type} [Group Y] {t : ℕ} (R : Numbered d t Y)
    (f : Y →* x.P.hull) (z : GeneratorCoset Y)

def pull (r : (L.request (z.project f)).Reply) : Answer Y :=
  Tables.shrink R ((x.withinCoset R f z).pullAnswer z.rep (L.restored (z.project f) r))

theorem pull_short (r : (L.request (z.project f)).Reply) :
    Tables.Compact t (L.pull R f z r) := Tables.shrink_compact _ _

theorem pull_exact (hz : z.solutions ⊆ f ⁻¹' L.schedule.expanded)
    {r : (L.request (z.project f)).Reply} (hr : (L.request (z.project f)).Good r) :
    values (L.pull R f z r) = z.solutions ∩ f ⁻¹' (x.P.lift.range : Set x.P.hull) := by
  apply (Tables.shrink_exact _ _).trans
  have hh : (z.project f).solutions ⊆ L.schedule.expanded := by
    rw [GeneratorCoset.project_correct]
    exact Set.image_subset_iff.mpr hz
  have he := L.restored_exact (z.project f) hh hr
  rw [GeneratorCoset.project_correct] at he
  have hs : values (L.restored (z.project f) r) ⊆ f '' z.solutions :=
    he ▸ Set.inter_subset_left
  apply ((x.withinCoset R f z).pullAnswer_exact _ _ hs).trans
  change z.solutions ∩ f ⁻¹' values (L.restored (z.project f) r) = _
  rw [he]
  ext y
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,⟨y,h.1,rfl⟩,h.2⟩⟩

end GI.Faithful.Linked.Presented.Late
