module

public import GIMachine.First.Affine.Chart.Letters.Frame
public import GITheory.Bound.Layers.Lift

@[expose] public section

/-!
# Lifting the triple and pair lists

Conjugate the given lift along the orbit representatives obtained by
testing equality downstairs. Projection produces the original ordered
triple list, including its choice of representatives. The next list
contains all ordered pairs whose images fail to commute.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters.Frame

open GI.Tables.Fixed.Recognition

variable (F : Frame)

abbrev orbit := (conjugate F.T).comap F.π

def reps := Sift.stages F.orbit F.z.marker F.p.gens (F.d ^ 3)

def turn (g : F.A) := g⁻¹ * F.hit.g * g

theorem turn_project (g : F.A) : F.π (F.turn g) = F.orbit.act F.z.marker g := by
  rw [turn, map_mul, map_mul, map_inv]
  rfl

def cycles := F.reps.map F.turn

theorem cycles_map : F.cycles.map F.π = F.z.triples := by
  rw [cycles, List.map_map, reps, orbit]
  have he : F.π ∘ F.turn = (conjugate F.T).act F.z.marker ∘ F.π :=
    funext F.turn_project
  rw [he, ← List.map_map, Sift.stages_map]
  rfl

theorem reps_bound : F.reps.length ≤ F.d ^ 3 := by
  have h := F.z.length
  rwa [← F.cycles_map, cycles, List.length_map, List.length_map] at h

abbrev Pair := F.A × F.A

def cross := F.cycles ×ˢ F.cycles

def keep (p : F.Pair) := decide (F.π p.1 * F.π p.2 ≠ F.π p.2 * F.π p.1)

def pairs := F.cross.filter F.keep

def point (p : F.Pair) := F.z.point (F.π p.1) (F.π p.2)

theorem points_map : (F.pairs.map F.point).dedup = F.z.points := by
  rw [Sample.points, Sample.pairs, ← F.cycles_map]
  have he : F.cycles.map F.π ×ˢ F.cycles.map F.π =
      F.cross.map (Prod.map F.π F.π) := by
    change (F.cycles.map F.π).flatMap (fun p => (F.cycles.map F.π).map (Prod.mk p)) =
      (F.cycles.flatMap (fun p => F.cycles.map (Prod.mk p))).map (Prod.map F.π F.π)
    simp only [List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  rw [he, List.filter_map, List.map_map]
  rfl

def tracks (p : F.Pair) (t : F.A) := F.z.tracks (F.π p.1) (F.π p.2) (F.π t)

theorem tracks_iff (p : F.Pair) (t : F.A) :
    F.tracks p t ↔ ∀ r ∈ F.cycles, Apart (F.π r) (F.π t) →
      Apart (F.π r) (F.π (p.2 * p.1 * p.2⁻¹)) → Apart (F.π r) (F.π p.1) := by
  rw [tracks, Sample.tracks, ← F.cycles_map]
  simp only [List.forall_mem_map, map_inv, map_mul]

theorem mem_point (p : F.Pair) (t : F.A) (ht : t ∈ F.cycles) :
    F.π t ∈ F.point p ↔ F.tracks p t := by
  rw [point, Sample.point, Finset.mem_filter, List.mem_toFinset, ← F.cycles_map,
    and_iff_right (List.mem_map_of_mem ht)]
  rfl

def test (v : F.A → F.A) (p q : F.Pair) :=
  ∀ t ∈ F.cycles, F.tracks p t ↔ F.tracks q (v t)

theorem equal_iff (p q : F.Pair) : F.test id p q ↔ F.point p = F.point q := by
  constructor
  · intro h
    ext t
    by_cases ht : t ∈ F.z.triples
    · rw [← F.cycles_map] at ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      rw [F.mem_point p a ha, F.mem_point q a ha]
      exact h a ha
    simp only [point, Sample.point, Finset.mem_filter, List.mem_toFinset, ht, false_and]
  · intro he t ht
    rw [← F.mem_point p t ht, he, F.mem_point q t ht]
    rfl

end GI.RAM.First.Affine.Chart.Letters.Frame
