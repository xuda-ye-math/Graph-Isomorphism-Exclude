module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Setting
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Panels.Blocks
public import GIReduce.Abelian.Preliminary.Quartic.Match.Numbered

@[expose] public section

/-!
# Testing agreement of the two tops

Both numbered projections reuse the faithful action of the chart
top. Each comparison is a pair of subgroup inclusions in the same
permutation domain. This branch is decided before introducing any
equal-top group.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

namespace Layer

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q)
    (hu : U.action = x.X.top) (S : GeneratorCoset x.X.H)

include hu in
theorem projection :
    (Match.topList x.q S x.π).map U.action = S.generators.map x.X.topMap := by
  rw [Match.topList,List.map_map,Query.topMap,x.valid.top,hu]
  rfl

theorem top_group :
    listGroup ((Match.topList x.q S x.π).map U.action) =
      ((Match.side x.q S).map x.π).map U.action := by
  rw [listGroup_map,Match.topList_eq]

abbrev sameTop (M : x.X.Lift) :=
  Match.common U x.q (x.matched M) x.X.r.second x.π

end Layer

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

theorem projection (S : ∀ i, GeneratorCoset (x i).X.H)
    (hs : PermList Γ (fun i => (S i).generators.map (x i).X.cover)) :
    PermList Γ (fun i => (Match.topList (x i).q (S i) (x i).π).map (U i).action) := by
  apply Word.congr (h.data.top (fun i => (x i).gen) (fun i => (S i).generators) hs)
  intro i
  exact congrArg (Codec.permutation _).list.put ((x i).projection (U i) (hu i) (S i)).symm

variable (M : ∀ i, (x i).X.Lift) (hM : ∀ i, (x i).X.Computed (M i))
include hM

theorem sameTop :
    Num Γ (fun i => bit ((x i).sameTop (U i) (M i) = true)) := by
  have hl := h.projection U hu (fun i => (x i).matched (M i)) (h.matched_generators M hM)
  have hr := h.projection U hu (fun i => (x i).X.r.second) h.data.coset.1
  have ht := h.data.topDegree
  apply (bit_and (hl.included hr ht) (hr.included hl ht)).congr
  intro i
  simp only [Layer.sameTop,Match.common_iff,← le_antisymm_iff,(x i).top_group,
    Subgroup.map_le_map_iff_of_injective (U i).injective]

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

