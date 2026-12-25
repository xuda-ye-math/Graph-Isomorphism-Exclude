module

public import Isomorphism.LogSquared.ProjectionRAM.Visible
public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Generators

@[expose] public section

/-! # Transport each generator through the selected representation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open GI.RAM.QuarticProjection.SingleExponential.Chief (SectionData ready Case)
open GI.RAM.QuarticProjection.Inflation.Chief (View)
open GI.RAM.First.Affine.Chart
namespace Selected
variable {x : α → Case}

section
variable (main : GI.CFSG) (u : Case)

def permutation (g : u.t.J.cover.group) := (action main u).act (u.B.cover.project g)

abbrev number := Inflated.number u.t (action main u) u.N

def locals : Numbered (action main u).n (action main u).n (action main u).act.range where
  action := (action main u).act.range.subtype
  injective := (action main u).act.range.subtype_injective
  gens := (u.B.cover.generators.map u.B.cover.project).map (action main u).act.rangeRestrict
  generated := by
    rw [listGroup_map,u.B.cover.generators_project,
      Subgroup.map_top_of_surjective _ (action main u).act.rangeRestrict_surjective]
  classBound := (GammaHat.perm (by simp)).subgroup _

theorem locals_map :
    (locals main u).gens.map (locals main u).action = u.t.J.cover.generators.map (permutation main u) := by
  change (((u.t.J.cover.generators.map u.B.cover.project).map
    (action main u).act.rangeRestrict).map (action main u).act.range.subtype) = _
  rw [List.map_map,List.map_map]
  rfl

end

theorem Shown.ambient (h : Shown Γ x) (main : GI.CFSG) :
    PermList Γ (fun i => (locals main (x i)).gens.map (locals main (x i)).action) := by
  let l := fun i => (x i).t.J.cover.generators
  let f := fun i => ⇑(x i).t.J.cover.group.subtype
  have p := Atom.Probe.entries (l := l) (f := f) h.gens h.size
  have r := (h.liftFin (fun i => (l i).length)).table main (fun z => (l z.1).get z.2) p
  have q := Atom.Probe.mapTables (l := l) (fun i => permutation main (x i))
    (Atom.Probe.count (l := l) (f := f) h.gens) r
  exact Word.congr q fun i => congrArg (Codec.permutation _).list.put (locals_map main (x i)).symm

end Selected

end GI.LogSquared.ProjectionRAM
end
