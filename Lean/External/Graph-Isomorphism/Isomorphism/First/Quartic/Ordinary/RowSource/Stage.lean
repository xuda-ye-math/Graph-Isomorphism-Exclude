module

public import Isomorphism.First.Quartic.Ordinary.RowSource.Filter
public import Isomorphism.First.Quartic.Ordinary.RowSource.Read

@[expose] public section

/-!
# The source, both sides and the offset of an ordinary stage

Only the common source needs another compression after the two columns
have been filtered and compressed. Passing to the source subgroup
leaves the underlying tables of both sides unchanged.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

namespace Instance

variable {b : Bool} (x : Instance b)

theorem lifted (l : List x.v.cover.group) (hl : listGroup l ≤ x.source.D) :
    (Service.liftList x.source.D l hl).map x.act = l.map x.v.cover.group.subtype := by
  change (Service.liftList x.source.D l hl).map
    (x.v.cover.group.subtype ∘ x.source.D.subtype) = _
  rw [← List.map_map,Service.liftList_map]

theorem left_tables :
    (x.s.left x.w).generators.map x.act =
      (x.s.slice.firstList x.w).map x.v.cover.group.subtype :=
  x.lifted (x.s.first x.w) (le_sup_left.trans (x.s.source_left x.w).ge)

theorem right_tables :
    (x.s.right x.w).generators.map x.act =
      (x.s.slice.secondList x.w).map x.v.cover.group.subtype :=
  x.lifted (x.s.second x.w) (le_sup_left.trans (x.s.source_right x.w).ge)

theorem source_tables :
    x.source.generators.map x.v.cover.group.subtype =
      compressGenerators ((x.s.slice.firstList x.w).map x.v.cover.group.subtype ++
        x.s.slice.gens.map x.v.cover.group.subtype) := by
  change (x.v.base.domain.reduce _).map x.v.base.cover.group.subtype = _
  rw [First.Quartic.Inflation.Plan.reduce_map,List.map_append]
  rfl

end Instance

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}

theorem Parsed.build (h : Parsed Γ x)
    (hs : PermList Γ (fun i => (x i).s.slice.gens.map (x i).v.cover.group.subtype)) :
    Data Γ x := by
  let J := fun i => (x i).v.base
  let S := fun i => (x i).s.slice
  let w := fun i => (x i).w
  have hn : Num Γ (fun i => (x i).v.degree) := h.given.size
  obtain ⟨hl,hr⟩ := Filter.columns (J := J) S hn hs w h.generators
  have ho := Filter.shift (J := J) S hn hs w h.rep
  refine ⟨h.given.degree,hn,h.given.measure,h.given.frame,hs,?_,?_,?_,ho⟩
  · exact Word.congr ((hl.append hs).compressed hn) fun i =>
      congrArg (Codec.permutation _).list.put (x i).source_tables.symm
  · exact Word.congr hl fun i =>
      congrArg (Codec.permutation _).list.put (x i).left_tables.symm
  · exact Word.congr hr fun i =>
      congrArg (Codec.permutation _).list.put (x i).right_tables.symm

theorem Data.readOfSlice (hd : Num Γ (fun i => (x i).d))
    (h : Word Γ (fun i => (x i).wire))
    (hs : Word Γ (fun i => (x i).s.slice.generatorBits)) :
    Data Γ x :=
  (parse hd h).build hs

theorem Data.roots (h : Data Γ x) :
    PermList Γ (fun i => (x i).source.roots.map (x i).source.cover) :=
  Word.congr h.source fun i => congrArg (Codec.permutation _).list.put
    ((x i).lifted (x i).source.generators le_rfl).symm

end GI.Quartic.OrdinaryRAM.Regular.Rows
