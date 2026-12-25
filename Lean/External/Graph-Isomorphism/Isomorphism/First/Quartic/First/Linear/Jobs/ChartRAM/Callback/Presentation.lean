module

public import Isomorphism.LogSquared.CoreRAM.Alphabet
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Exact
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Align
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Layout
public import Isomorphism.First.Quartic.Ordinary.ChildTop.Result
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Dispatch

@[expose] public section

/-!
# A common presentation for the two ordinary returns

The chart may be the original chart or its paired center chart. In
both cases the same denominator is appended to both input lists.
The ordinary job reverses the two cosets, so its return is filtered
inside the original, unsaturated left coset.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful

open GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine

open GI.Tasks GI.Faithful.Ordinary.Frame

open GI.Abelian.Preliminary GI.RAM.ShortRead.Pullback

namespace Callback


structure FrameJob where
  d : ℕ
  hd : 5 ≤ d
  measure : ℕ
  n : ℕ
  s : ℕ
  H : Subgroup (Perm n)
  Q : Subgroup (Perm s)
  I : Type
  [index : Fintype I]
  [dec : DecidableEq I]
  C : Cover.Chart H Q I n
  B : List H
  gen : listGroup B = ⊤
  N : List H
  L : C.Layout
  mask : L.Masked
  G : Type
  [group : Group G]
  K : I → Type
  [groups : ∀ i, Group (K i)]
  q : H →* G
  π : G →* Q
  e : π.ker ≃* (∀ i, K i)
  cut : C.Cut q π e N
  geometry : cut.Geometry L
  gamma : GammaHat d G
  z : Test H

attribute [instance] FrameJob.index FrameJob.dec FrameJob.group FrameJob.groups

namespace FrameJob

variable (x : FrameJob)

abbrev j := x.cut.job x.B x.gen x.gamma x.z
abbrev F := x.cut.frame x.B x.gen x.gamma x.z x.L x.geometry
abbrev top := x.Q.subtype.comp x.C.top
abbrev input : Gate.Input := ⟨⟨x.d,x.hd,x.j⟩,x.F,x.measure⟩
abbrev recover := Cover.Chart.Cut.recover x.N x.z

theorem pointwise : FrameTable.Pointwise x.F :=
  x.cut.frame_pointwise x.B x.gen x.gamma x.z x.L x.geometry x.mask

end FrameJob

structure Presentation {α : Type} (Γ : Context α) (x : α → FrameJob) : Prop where
  degree : Num Γ (fun i => (x i).d)
  work : Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (x i).d)
  measure : Num Γ (fun i => (x i).measure)
  size : Num Γ (fun i => (x i).n)
  topDegree : Num Γ (fun i => (x i).s)
  key : Word Γ (fun i => FrameTable.Promotion.key ((x i).C.slotIndex ∘ (x i).L.owner))
  cover : PermList Γ (fun i => (x i).B.map (x i).H.subtype)
  top : PermList Γ (fun i => (x i).B.map (x i).top)
  roots : PermList Γ (fun i => (x i).C.roots.map (x i).H.subtype)
  relations : PermList Γ (fun i => (x i).N.map (x i).H.subtype)
  left : Word Γ (fun i => coset (x i).H.subtype (x i).z.left)
  right : Word Γ (fun i => coset (x i).H.subtype (x i).z.right)

variable {α β : Type} {Γ : Context α} {x : α → FrameJob}

namespace Presentation

variable (h : Presentation Γ x)
include h

theorem reindex (e : β → α) : Presentation (Γ.reindex e) (fun i => x (e i)) :=
  ⟨h.degree.reindex e,h.work.reindex e,h.measure.reindex e,h.size.reindex e,
    h.topDegree.reindex e,h.key.reindex e,Word.reindex h.cover e,Word.reindex h.top e,
    Word.reindex h.roots e,Word.reindex h.relations e,h.left.reindex e,h.right.reindex e⟩

theorem reduce (l : ∀ i, List (x i).H)
    (hl : PermList Γ (fun i => (l i).map (x i).H.subtype)) :
    PermList Γ (fun i => ((x i).C.view.reduce (l i)).map (x i).H.subtype) := by
  apply Word.congr (hl.compressed h.size)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (x i).C.view (x i).H.subtype (x i).H.subtype_injective (l i)).symm

theorem reducedCoset (v : ∀ i, GeneratorCoset (x i).H)
    (hv : Word Γ (fun i => coset (x i).H.subtype (v i))) :
    Word Γ (fun i => coset (x i).H.subtype
      (Cover.Chart.Cut.shorter (x i).C (Cover.saturate (x i).N (v i)))) := by
  have hw := Replies.saturate (fun i => (x i).H.subtype) h.size (fun i => (x i).N)
    v h.relations hv
  obtain ⟨hg,hr⟩ := parts (fun i => (x i).H.subtype)
    (fun i => Cover.saturate (x i).N (v i)) h.size hw
  exact Word.append (h.reduce _ hg) hr

end Presentation
end Callback
end GI.Quartic.Large.Linear.Jobs.ChartRAM


