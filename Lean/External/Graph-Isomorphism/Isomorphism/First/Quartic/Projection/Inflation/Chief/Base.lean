module

public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Table
public import GIMachine.First.Quartic.Projection.Inflation.Plan.Slice
public import Isomorphism.First.Quartic.Projection.Number

@[expose] public section

/-!
# The local permutation image on a perfect interval

The small group is the image of the conjugation homomorphism. Its
generators are the images of the original cover generators, whereas
the search for the seed uses the reduced generators of the full slice.
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief

open GI.Faithful GI.Faithful.Layer Formula First First.Image
open GI.Quartic.Inflation (action seed_order)

section Local
variable {d : ℕ} {J : TopBase d} {B U : Slice J} (w : PerfectStep B U)

def locals : Numbered (action w).n (action w).n (action w).act.range where
  action := (action w).act.range.subtype
  injective := (action w).act.range.subtype_injective
  gens := (B.cover.generators.map B.cover.project).map (action w).act.rangeRestrict
  generated := by
    rw [listGroup_map,B.cover.generators_project,
      Subgroup.map_top_of_surjective _ (action w).act.rangeRestrict_surjective]
  classBound := (GammaHat.perm (by simp)).subgroup _

theorem locals_map :
    (locals w).gens.map (locals w).action =
      J.cover.generators.map (points w.context).toPerm := by
  change (((J.cover.generators.map B.cover.project).map
    (action w).act.rangeRestrict).map (action w).act.range.subtype) = _
  rw [List.map_map,List.map_map]
  rfl

end Local

variable {α : Type} {Γ : Context α} {d : α → ℕ} {J : ∀ a, TopBase (d a)}
    {B U : ∀ a, Slice (J a)} (w : ∀ a, PerfectStep (B a) (U a))

abbrev Known (Γ : Context α) (w : ∀ a, PerfectStep (B a) (U a)) :=
  View Γ (fun a => (w a).context)

theorem known (hn : Num Γ (fun a => (J a).degree))
    (hg : PermList Γ (fun a => (J a).cover.generators.map (J a).cover.group.subtype))
    (hl : First.Quartic.Inflation.Plan.Given Γ B)
    (hu : First.Quartic.Inflation.Plan.Given Γ U)
    (hc : Num Γ (fun a => GI.Quartic.requestScale (d a))) : Known Γ w :=
  View.read (fun a => (w a).context) hn hl hu
    (First.Quartic.Inflation.Plan.full (J := J) hn hg) hc (fun a => seed_order (w a) _)

theorem ambient (h : Known Γ w)
    (hg : PermList Γ (fun a => (J a).cover.generators.map (J a).cover.group.subtype)) :
    PermList Γ (fun a => (locals (w a)).gens.map (locals (w a)).action) := by
  let l := fun a => (J a).cover.generators
  let f := fun a => ⇑(J a).cover.group.subtype
  have p := Atom.Probe.entries (l := l) (f := f) hg h.size
  have r := (h.liftFin (fun a => (l a).length)).table (fun z => (l z.1).get z.2) p
  have q := Atom.Probe.mapTables (l := l) (fun a => (points (w a).context).toPerm)
    (Atom.Probe.count (l := l) (f := f) hg) r
  exact Word.congr q fun a => congrArg (Codec.permutation _).list.put (locals_map (w a)).symm

end GI.RAM.QuarticProjection.Inflation.Chief
