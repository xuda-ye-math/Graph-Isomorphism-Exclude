module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Encode

@[expose] public section

/-!
# Ordered graph lists of the center comparison

The first column repeats the input with identity entries appended.
The second column appends the whole center preimage or the invisible
subgroup. This gives the ambient list, its top column, the top
kernel and both diagonal lists in their prescribed order.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Abelian.Preliminary.Centers

open GI.RAM.First.Quartic.Inflation.Affine.Principal

namespace Twin

variable {α β : Type} {Γ : Context α} {t : α → Twin}

structure Input (Γ : Context α) (t : α → Twin) : Prop where
  chart : Given Γ (fun i => (t i).x)

namespace Input

variable (h : Input Γ t)
include h

theorem reindex (e : β → α) : Input (Γ.reindex e) (fun i => t (e i)) :=
  ⟨h.chart.reindex e⟩

theorem liftFin (n : α → ℕ) : Input (Γ.bindFin n) (fun z => t z.1) :=
  ⟨h.chart.liftFin n⟩

theorem degree : Num Γ (fun i => (t i).x.n + (t i).x.n) :=
  h.chart.data.degree.add h.chart.data.degree

theorem centers : PermList Γ (fun i => (t i).W.map (t i).x.H.subtype) := by
  apply Word.congr (h.chart.control (fun i => (t i).selected)).centers
  intro i
  dsimp only
  rw [← (t i).x.action]
  rfl

theorem graph (s l : ∀ i, List (t i).x.H)
    (hs : PermList Γ (fun i => (s i).map (t i).x.H.subtype))
    (hl : PermList Γ (fun i => (l i).map (t i).x.H.subtype)) :
    PermList Γ (fun i => (Cover.graph (s i) (l i)).map (t i).square) := by
  let u := fun i => (t i).x.H.subtype
  have hn := h.chart.data.degree
  have h₁ := lifted_first u u s l (fun _ => id) hs hl hn
  have h₂ := lifted_second u s l (fun _ => id) hl hs
  exact SumRows.join (fun i => Cover.graph (s i) (l i)) (fun i a => u i a.1)
    (fun i a => u i a.2) hn hn h₁ h₂

theorem top : PermList Γ (fun i => (t i).B.map (t i).top) := by
  have hw := lifted_first (fun i => (t i).x.Q.subtype.comp (t i).x.C.top)
    (fun i => (t i).x.H.subtype) (fun i => (t i).x.B) (fun i => (t i).W)
    (fun _ => id) h.chart.top h.centers h.chart.data.topDegree
  apply Word.congr hw
  intro i
  exact congrArg (Codec.permutation _).list.put (t i).top_eq.symm

theorem generators (s : ∀ i, List (t i).x.H)
    (hs : PermList Γ (fun i => (s i).map (t i).x.H.subtype)) :
    PermList Γ (fun i => ((t i).generators (s i)).map (t i).H.subtype) :=
  Word.congr (h.graph s (fun i => (t i).W) hs h.centers)
    (fun i => congrArg (Codec.permutation _).list.put ((t i).generators_eq (s i)).symm)

theorem relations (s : ∀ i, List (t i).x.H)
    (hs : PermList Γ (fun i => (s i).map (t i).x.H.subtype)) :
    PermList Γ (fun i => ((t i).relations (s i)).map (t i).H.subtype) :=
  Word.congr (h.graph s (fun i => (t i).x.C.invisible) hs h.chart.invisible)
    (fun i => congrArg (Codec.permutation _).list.put ((t i).relations_eq (s i)).symm)

theorem cover : PermList Γ (fun i => (t i).B.map (t i).H.subtype) :=
  h.generators (fun i => (t i).x.B) h.chart.cover

theorem roots : PermList Γ (fun i => (t i).C.roots.map (t i).H.subtype) :=
  h.generators (fun i => (t i).x.C.roots) h.chart.roots

theorem residual : PermList Γ (fun i => (t i).N.map (t i).H.subtype) :=
  h.relations (fun i => (t i).x.C.residual) (h.chart.residual (fun i => (t i).selected))

end Input
end Twin
end GI.Quartic.Large.Linear.Jobs.ChartRAM
