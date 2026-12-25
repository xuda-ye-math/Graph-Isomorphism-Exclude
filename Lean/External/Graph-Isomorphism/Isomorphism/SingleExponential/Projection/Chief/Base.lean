module

public import Isomorphism.First.Enumeration.Projection.Inflation.Chief.Base
public import Isomorphism.SingleExponential.Projection.Chief.Table

@[expose] public section

/-!
# Original generators on the recovered action

The image calculation uses the generators of the original cover in
their supplied order. It needs no information about the kernel outside
the interval of the current chief step.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Chief

open GI.Faithful GI.Faithful.Layer Formula First First.Image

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

end GI.RAM.QuarticProjection.SingleExponential.Chief
