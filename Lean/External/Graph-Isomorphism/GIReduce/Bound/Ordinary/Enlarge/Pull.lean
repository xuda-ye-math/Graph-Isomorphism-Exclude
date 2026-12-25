module

public import GIReduce.Bound.Ordinary.Enlarge.Recover

@[expose] public section

/-!
# Restoring a projected side inside a correlated coset

The preimage is restricted to the original coset. Sifting a
projected answer therefore preserves all correlations with other
components. Compression bounds the output even on bad traces.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

variable {Y : Type} [Group Y] {t : ℕ} (R : Numbered d t Y)
    (f : Y →* x.P.hull) (z : GeneratorCoset Y)

def withinCoset : Lifts f (listGroup z.generators) :=
  Lifts.compute R.action x.permutation R.injective x.permutation_injective f z.generators

def pull (r : (x.request (z.project f)).Reply) : Answer Y :=
  Tables.shrink R ((x.withinCoset R f z).pullAnswer z.rep (x.restored (z.project f) r))

theorem pull_short (r : (x.request (z.project f)).Reply) :
    Tables.Compact t (x.pull R f z r) := Tables.shrink_compact _ _

theorem pull_exact {r : (x.request (z.project f)).Reply}
    (hr : (x.request (z.project f)).Good r) :
    values (x.pull R f z r) = z.solutions ∩ f ⁻¹' (x.P.lift.range : Set x.P.hull) := by
  apply (Tables.shrink_exact _ _).trans
  have he := x.restored_exact (z.project f) hr
  rw [GeneratorCoset.project_correct] at he
  have hs : values (x.restored (z.project f) r) ⊆ f '' z.solutions :=
    he ▸ Set.inter_subset_left
  apply ((x.withinCoset R f z).pullAnswer_exact _ _ hs).trans
  change z.solutions ∩ f ⁻¹' values (x.restored (z.project f) r) = _
  rw [he]
  ext y
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,⟨y,h.1,rfl⟩,h.2⟩⟩

theorem within_size :
    (x.withinCoset R f z).kernel.length ≤ z.generators.length + ((s+n)+t)*(t+(s+n)) :=
  Lifts.kernelList_length _ _ R.injective _ _

end GI.Faithful.Linked.Presented
