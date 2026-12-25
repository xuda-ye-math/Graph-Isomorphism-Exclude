module

public import Isomorphism.First.Enumeration.Projection.Inflation.Chief.Table

@[expose] public section

/-!
# Original generators on the recovered action

The image calculation uses the generators of the original cover in
their supplied order. It needs no information about the kernel outside
the interval of the current chief step.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Chief.Recovered

open GI.Faithful GI.Faithful.Layer Formula First First.Image

namespace Case

variable (x : Case)

def locals : Numbered x.action.n x.action.n x.action.act.range where
  action := x.action.act.range.subtype
  injective := x.action.act.range.subtype_injective
  gens := (x.B.cover.generators.map x.B.cover.project).map x.action.act.rangeRestrict
  generated := by
    rw [listGroup_map,x.B.cover.generators_project,
      Subgroup.map_top_of_surjective _ x.action.act.rangeRestrict_surjective]
  classBound := (GammaHat.perm (by simp)).subgroup _

theorem locals_map :
    x.locals.gens.map x.locals.action = x.t.J.cover.generators.map x.table := by
  change (((x.t.J.cover.generators.map x.B.cover.project).map
    x.action.act.rangeRestrict).map x.action.act.range.subtype) = _
  rw [List.map_map,List.map_map]
  rfl

end Case

variable {α : Type} {Γ : Context α} {x : α → Case}

theorem Known.ambient (h : Known Γ x)
    (hg : PermList Γ (fun i => (x i).t.J.cover.generators.map (x i).t.J.cover.group.subtype)) :
    PermList Γ (fun i => (x i).locals.gens.map (x i).locals.action) := by
  let l := fun i => (x i).t.J.cover.generators
  let f := fun i => ⇑(x i).t.J.cover.group.subtype
  have p := Atom.Probe.entries (l := l) (f := f) hg h.size
  have r := (h.liftFin (fun i => (l i).length)).table (fun z => (l z.1).get z.2) p
  have q := Atom.Probe.mapTables (l := l) (fun i => (x i).table)
    (Atom.Probe.count (l := l) (f := f) hg) r
  exact Word.congr q fun i => congrArg (Codec.permutation _).list.put (x i).locals_map.symm

end GI.RAM.QuarticProjection.Inflation.Chief.Recovered
