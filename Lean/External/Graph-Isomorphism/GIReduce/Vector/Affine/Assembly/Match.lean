module

public import GIReduce.Vector.Affine.Assembly.Matrix

@[expose] public section

/-!
# The independent coset and its inverse image

Greedy matching of the local fibers produces a coset in the full
wreath product. The permutation image of an original cover element
belongs to that coset precisely when all affine equations hold.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

namespace Service

variable {a : ℕ} (L : Service a w i)

def represent (z : L.grid.Assignment) := z.coset.project L.chart.encode

theorem represent_iff (z : L.grid.Assignment) (hs : N.action.Simple) (g : N.G) :
    L.chart.action g ∈ (L.represent z).solutions ↔ g ∈ x.solutions := by
  rw [represent,GeneratorCoset.project_correct,Chart.action,MonoidHom.comp_apply,L.chart.injective.mem_set_image]
  exact (z.coset_iff L.rectangle _).trans (L.all_iff hs g)

theorem assignment_length (z : L.grid.Assignment) :
    (L.represent z).generators.length ≤ w.points.length * (L.chart.n ^ 2 + w.points.length) := by
  change (z.generators.map L.chart.encode).length ≤ _
  rw [List.length_map]
  refine z.generators_length _ fun j => (L.atPair j (z.σ j)).short _ ?_
  rw [← L.grid_eq,z.matched_eq]

def allowed : Option (GeneratorCoset (Perm (Fin L.chart.width))) :=
  match h : L.grid.find with
  | none => none
  | some _ => some (L.represent (L.grid.success h))

theorem exact (hs : N.action.Simple) :
    L.chart.action ⁻¹' answers L.allowed = x.solutions := by
  ext g
  rw [Set.mem_preimage,allowed]
  split
  next h =>
    refine iff_of_false id fun hg => ?_
    have he := (L.all_iff hs g).mpr hg
    exact L.grid.failure L.rectangle h (L.chart.induce g).outer⁻¹ (fun j => ⟨_,he j⟩)
  next h => exact L.represent_iff _ hs g

theorem short {z : GeneratorCoset (Perm (Fin L.chart.width))} (hz : L.allowed = some z) :
    z.generators.length ≤ w.points.length * (L.chart.n ^ 2 + w.points.length) := by
  rw [allowed] at hz
  split at hz
  · contradiction
  · cases Option.some.inj hz
    exact L.assignment_length _

end Service
end GI.Vector.Affine.Job.Seed
