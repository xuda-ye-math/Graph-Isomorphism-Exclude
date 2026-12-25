module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Cover
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Readout

@[expose] public section

/-!
# Normalizing the two sides of an attachment

Both the simultaneous subgroup and the completed right coset are
available in the chart cover. Restriction to the first segment
supplies their top images. The ordinary chart compiler can now
compute the normalization and undo it on the answer.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Affine.Chart

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal (Address)

namespace Query

variable (q : Query) (h : q.a.gate) (c : GeneratorCoset q.Top)

abbrev right := (q.question h c).second
abbrev translated (b : q.ChartAnswer) :=
  (q.question h c).restore (q.θ h) (q.shifts h c) b

theorem right_eq : Pullback.coset q.Cover.subtype (q.right h c) =
    Pullback.coset q.chart (q.completed c h) := by
  change Pullback.coset q.Cover.subtype ((q.completed c h).project q.chart.rangeRestrict) = _
  rw [Pullback.coset,Meet.project_twice]
  rfl

end Query

namespace Data

variable {α : Type} {Γ : Formula.Context α} {x : α → Query} (h : Data Γ x)

include h

variable (valid : ∀ a, (x a).a.gate)
    (c : ∀ a, GeneratorCoset (x a).Top)
    (fit : ∀ a, (x a).MatchesCoset (c a))
    (hc : Word Γ (fun a => Pullback.coset (x a).Top.subtype (c a)))

include valid fit hc

theorem right : Word Γ (fun a => Pullback.coset (x a).Cover.subtype
    ((x a).right (valid a) (c a))) :=
  (h.completed valid c fit hc).congr (fun a => ((x a).right_eq (valid a) (c a)).symm)

theorem rightTop : Word Γ (fun a => Pullback.coset ((x a).readout (valid a))
    ((x a).right (valid a) (c a))) := by
  let p := fun a => (x a).right (valid a) (c a)
  obtain ⟨gs,rep⟩ := Pullback.parts (fun a => (x a).Cover.subtype) p h.chartDegree
    (h.right valid c fit hc)
  exact Word.append (h.topList valid (fun a => (p a).generators) gs)
    (h.readout valid (fun a => (p a).rep) rep)

theorem address : Address (fun a => (x a).Cover.subtype) (fun a => (x a).Top.subtype)
    (fun a => (x a).θ (valid a)) (fun a => (x a).question (valid a) (c a)) Γ :=
  ⟨h.chartDegree,h.jointDegree,h.seed,h.topList valid (fun a => (x a).seed) h.seed,
    h.right valid c fit hc,h.rightTop valid c fit hc⟩

theorem firstSide : PermList Γ (fun a =>
    ((x a).normalized (valid a) (c a)).first.map (x a).Cover.subtype) :=
  (h.address valid c fit hc).first (fun a => (x a).Cover.subtype_injective)
    (fun a => (x a).Top.subtype_injective)

theorem secondSide : Word Γ (fun a => Pullback.coset (x a).Cover.subtype
    ((x a).normalized (valid a) (c a)).second) :=
  (h.address valid c fit hc).second (fun a => (x a).Cover.subtype_injective)
    (fun a => (x a).Top.subtype_injective)

theorem translated (b : ∀ a, (x a).ChartAnswer)
    (hb : Word Γ (fun a => response (x a).Cover.subtype (b a))) :
    Word Γ (fun a => response (x a).Cover.subtype ((x a).translated (valid a) (c a) (b a))) :=
  (h.address valid c fit hc).restore (fun a => (x a).Cover.subtype_injective)
    (fun a => (x a).Top.subtype_injective) b hb

end Data

end GI.Quartic.Large.Linear.Jobs.Join
