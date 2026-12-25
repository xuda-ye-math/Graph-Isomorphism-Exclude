module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Complete
public import GIMachine.First.Atom.Pointwise.Columns

@[expose] public section

/-!
# Reading the joint top from the chart cover

A chart element may have many synchronized preimages. Its top is the
restriction to the first segment, independently of the chosen preimage.
The same restriction works for every generator of every coset.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

open GI.Abelian.Preliminary GI.Abelian.Types.Projection.Rows

namespace Query

variable (q : Query)

abbrev Cover := q.chart.range
abbrev enter := q.chart.rangeRestrict.comp q.diagonal
abbrev ChartAnswer := Tables.Answer q.Cover
abbrev seed := q.child.frame.gens.map q.enter

variable (h : q.a.gate)

abbrev roster := q.child.problem.roster q.a.system q.a.base q.a.relations h.2 q.child.pair
abbrev C := (q.roster h).chart q.rowView
abbrev L := (q.roster h).layout q.rowView
abbrev basis := (q.roster h).chartGens q.rowView
abbrev hidden := (q.copies (q.invisible h)).map q.chart.rangeRestrict
abbrev θ := (q.C h).top
abbrev readout := q.Top.subtype.comp (q.θ h)

theorem restrict (z : q.Cover) (i : Fin q.dimension) :
    z.val (Fin.castAdd (q.count*q.width) i) =
      Fin.castAdd (q.count*q.width) (q.readout h z i) := by
  obtain ⟨g,rfl⟩ := q.chart.rangeRestrict_surjective z
  have he : q.θ h (q.chart.rangeRestrict g) = q.outer g := (q.roster h).chart_top q.rowView g
  change q.chart g _ = Fin.castAdd _ ((q.θ h (q.chart.rangeRestrict g)).val i)
  rw [he]
  exact q.lines.numberRows_top q.rowView g i

theorem seed_eq : q.seed.map q.Cover.subtype = q.simultaneousList := by
  rw [seed,List.map_map]
  rfl

theorem basis_eq : (q.basis h).map q.Cover.subtype = q.syncList.map q.chart := by
  change (q.syncList.map q.chart.rangeRestrict).map q.Cover.subtype = _
  rw [List.map_map]
  rfl

theorem hidden_eq :
    (q.hidden h).map q.Cover.subtype = (q.copies (q.invisible h)).map q.chart := by
  rw [hidden,List.map_map]
  rfl

variable (c : GeneratorCoset q.Top)

abbrev question := chartRequest q.diagonal q.chart q.child.frame.gens
  ((q.completed c h).project q.chart.rangeRestrict)
abbrev shifts := (q.roster h).lifts q.rowView q.diagonal q.child.frame.gens (q.completed c h)
abbrev normalized := (q.question h c).rebase (q.θ h) (q.shifts h c)
abbrev test := q.child.problem.syncTest q.a.system q.a.base q.child.pair q.a.relations
  h.2 q.a.cells h.1 c

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

theorem seed : PermList Γ (fun a => (x a).seed.map (x a).Cover.subtype) :=
  Word.congr h.simultaneousList (fun a => congrArg (Codec.permutation _).list.put (x a).seed_eq.symm)

theorem basis (valid : ∀ a, (x a).a.gate) :
    PermList Γ (fun a => ((x a).basis (valid a)).map (x a).Cover.subtype) :=
  Word.congr h.syncList (fun a => congrArg (Codec.permutation _).list.put
    ((x a).basis_eq (valid a)).symm)

theorem hidden (valid : ∀ a, (x a).a.gate) :
    PermList Γ (fun a => ((x a).hidden (valid a)).map (x a).Cover.subtype) :=
  Word.congr (h.hiddenCopies valid) (fun a => congrArg (Codec.permutation _).list.put
    ((x a).hidden_eq (valid a)).symm)

theorem readout (valid : ∀ a, (x a).a.gate) (g : ∀ a, (x a).Cover)
    (hg : Scan.Table Γ (fun a => (g a).val)) :
    Scan.Table Γ (fun a => (x a).readout (valid a) (g a)) :=
  Atom.Pointwise.left_table (m := fun a => (x a).count * (x a).width)
    h.jointDegree hg (fun a => (x a).restrict (valid a) (g a))

theorem topList (valid : ∀ a, (x a).a.gate) (l : ∀ a, List (x a).Cover)
    (hl : PermList Γ (fun a => (l a).map (x a).Cover.subtype)) :
    PermList Γ (fun a => (l a).map ((x a).readout (valid a))) :=
  Atom.Pointwise.left_list l (fun a => (x a).readout (valid a)) (fun a => (x a).Cover.subtype)
    h.jointDegree (h.count.mul h.parent.support) hl (fun a => (x a).restrict (valid a))

end Data

end GI.Quartic.Large.Linear.Jobs.Join
