module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Complete
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Rebase

@[expose] public section

/-!
# Reading the top action by restricting the chart to its left points
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Source

variable (s : Source)

abbrev theta := (s.direct none).top
abbrev exposed := s.readout.comp s.theta
abbrev enter := s.encode.comp s.together
abbrev oldSide := s.N.gens.map s.enter

abbrev question (v : s.ChartCoset) : s.Request :=
  GI.Abelian.Preliminary.chartRequest s.together s.chart.map s.N.gens v

abbrev shifts (v : s.ChartCoset) := Lifts.compute s.Cover.subtype s.readout
  s.Cover.subtype_injective s.Top.subtype_injective s.theta (s.question v).first

abbrev normalized (v : s.ChartCoset) := (s.question v).rebase s.theta (s.shifts v)

theorem exposed_val (y : s.Cover) : s.exposed y = (s.theta y).val := rfl

theorem exposes (y : s.Cover) (j : Fin s.x.F.degree) :
    y.val (Fin.castAdd s.carriers.length j) =
    Fin.castAdd s.carriers.length (s.exposed y j) := by
  obtain ⟨_,z,rfl⟩ := y
  have he : s.theta (s.encode z) = s.outer z :=
    s.task.principal_read s.x.F s.q.inside s.active s.x.exact _ z
  rw [s.exposed_val]
  exact (s.chart_left z j).trans
    (congrArg (fun y : s.Top => Fin.castAdd s.carriers.length (y.val j)) he.symm)

end Source

theorem coset_word {α : Type} {Γ : Formula.Context α} {H : α → Type} [∀ i, Group (H i)]
    {m : α → ℕ} (f : ∀ i, H i →* Perm (m i)) (c : ∀ i, GeneratorCoset (H i))
    (hl : PermList Γ (fun i => (c i).generators.map (f i)))
    (hr : Scan.Table Γ (fun i => f i (c i).rep)) :
    Word Γ (fun i => ShortRead.Pullback.coset (f i) (c i)) :=
  Word.append hl hr

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem chartTop (y : ∀ i, (u i).Cover)
    (hy : Scan.Table Γ (fun i => (y i).val)) :
    Scan.Table Γ (fun i => (u i).exposed (y i)) :=
  Atom.Pointwise.left_table (m := fun i => (u i).carriers.length)
    h.degree hy (fun i => (u i).exposes (y i))

theorem chartTops (ys : ∀ i, List (u i).Cover)
    (hy : PermList Γ (fun i => (ys i).map (u i).Cover.subtype)) :
    PermList Γ (fun i => (ys i).map (u i).exposed) :=
  Atom.Pointwise.left_list ys (fun i => ⇑(u i).exposed) (fun i => ⇑(u i).Cover.subtype)
    h.degree h.copiedSize hy (fun i => (u i).exposes)

theorem oldSide :
    PermList Γ (fun i => (u i).oldSide.map (u i).Cover.subtype) := by
  have he := Batch.codec (xs := fun i => (u i).N.gens.map (u i).together)
    (fun i => Codec.permutation (u i).width) (fun i => ⇑(u i).chart.map)
    (h.diagonal printImage)
  apply Word.congr he
  intro i
  dsimp only [Source.oldSide]
  erw [List.map_map,List.map_map]
  rfl

variable (v : ∀ i, (u i).ChartCoset)
    (hv : Word Γ (fun i => ShortRead.Pullback.coset (u i).Cover.subtype (v i)))
include hv

theorem chartCoset : Word Γ (fun i => ShortRead.Pullback.coset (u i).exposed (v i)) := by
  obtain ⟨hg,hr⟩ := ShortRead.Pullback.parts (fun i => (u i).Cover.subtype) v h.width hv
  have hl := h.chartTops (fun i => (v i).generators) hg
  have hp := h.chartTop (fun i => (v i).rep) hr
  exact coset_word (fun i => (u i).exposed) v hl hp

theorem chartAddress :
    Address (fun i => (u i).Cover.subtype) (fun i => (u i).readout) (fun i => (u i).theta)
      (fun i => (u i).question (v i)) Γ := by
  have ht := h.chartTops (fun i => (u i).oldSide) h.oldSide
  refine ⟨h.width,h.degree,?_,?_,?_,?_⟩
  · exact h.oldSide
  · exact ht
  · exact hv
  exact h.chartCoset v hv

theorem normalized :
    Word Γ (fun i => (u i).requestWord ((u i).normalized (v i))) :=
  (h.chartAddress v hv).request (fun i => (u i).Cover.subtype_injective)
    (fun i => (u i).Top.subtype_injective)

theorem restored (c : ∀ i, (u i).ChartAnswer)
    (hc : Word Γ (fun i => Jobs.response (u i).Cover.subtype (c i))) :
    Word Γ (fun i => Jobs.response (u i).Cover.subtype
      (((u i).question (v i)).restore (u i).theta ((u i).shifts (v i)) (c i))) :=
  (h.chartAddress v hv).restore (fun i => (u i).Cover.subtype_injective)
    (fun i => (u i).Top.subtype_injective) c hc

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
