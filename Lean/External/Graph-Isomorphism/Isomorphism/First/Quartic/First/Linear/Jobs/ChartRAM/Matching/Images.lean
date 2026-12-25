module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Common

@[expose] public section

/-!
# Exact presentations of the marked images

A generator of a panel is a pair consisting of its old top and
its motion on the marked letters. The faithful degree is the sum
of the two degrees. The lists retain the source order throughout.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.Quartic.Aligned.Common (viewed_list)

namespace Layer

variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q) (S : GeneratorCoset x.X.H)

abbrev Xtop := (Match.side x.q S).map x.π
abbrev presentation := x.motion.numbered U x.q S x.gamma
abbrev upper := Match.numberedTop U x.q S x.π
abbrev boardMap := (Match.board U _).comp (x.motion.image.comp x.q)

theorem presentation_list :
    (x.presentation U S).gens.map (x.presentation U S).action =
      S.generators.map (x.boardMap U) := by
  refine (viewed_list _ _ (x.motion.imageList_eq x.q S) (Match.board U _)).trans ?_
  rw [Match.Motion.imageList,List.map_map]
  rfl

theorem upper_list :
    (x.upper U S).gens.map (x.upper U S).action =
      (Match.topList x.q S x.π).map U.action :=
  viewed_list _ _ (Match.topList_eq x.q S x.π) U.action

theorem upper_rows :
    (x.upper U S).gens.map (x.motion.window (x.Xtop S)).rows =
      S.generators.map x.rowMap := by
  refine (viewed_list _ _ (Match.topList_eq x.q S x.π) x.motion.rows).trans ?_
  rw [Match.topList,List.map_map,Layer.rowMap,x.valid.top]
  rfl

variable (T : GeneratorCoset x.X.H) (he : x.Xtop S = x.Xtop T)

theorem panel_top :
    (x.presentation U S).gens.map ((x.upper U T).action.comp (x.motion.panel he).top) =
      (Match.topList x.q S x.π).map U.action := by
  refine (viewed_list _ _ (x.motion.imageList_eq x.q S)
    (U.action.comp (MonoidHom.fst _ _))).trans ?_
  rw [Match.Motion.imageList,Match.topList,List.map_map,List.map_map]
  rfl

theorem panel_moves :
    (x.presentation U S).gens.map (x.motion.panel he).action = S.generators.map x.markMap := by
  refine (viewed_list _ _ (x.motion.imageList_eq x.q S) (MonoidHom.snd _ _)).trans ?_
  rw [Match.Motion.imageList,List.map_map]
  rfl

end Layer

namespace Control

variable {α β : Type} {Γ : Context α} {x : α → Layer} (h : Control Γ x)

include h

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

variable (S : ∀ i, GeneratorCoset (x i).X.H)
    (hs : PermList Γ (fun i => (S i).generators.map (x i).X.cover))
include hs

theorem boardList : PermList Γ (fun i => (S i).generators.map ((x i).boardMap (U i))) := by
  have ht := h.projection U hu S hs
  have ha : PermList Γ (fun i => (S i).generators.map
      ((U i).action.comp ((x i).π.comp (x i).q))) := by
    apply Word.congr ht
    intro i
    simp only [Match.topList,List.map_map]
    rfl
  exact First.Quartic.Inflation.Affine.Principal.SumRows.join (fun i => (S i).generators)
    (fun i => (U i).action.comp ((x i).π.comp (x i).q)) (fun i => (x i).markMap)
    h.data.topDegree (h.size.mul h.width) ha (h.marks (fun i => (S i).generators) hs)

theorem presentation : PermList Γ (fun i => ((x i).presentation (U i) (S i)).gens.map
    ((x i).presentation (U i) (S i)).action) :=
  Word.congr (h.boardList U hu S hs) (fun i =>
    congrArg (Codec.permutation _).list.put ((x i).presentation_list (U i) (S i)).symm)

end Control
end GI.Quartic.Large.Linear.Jobs.ChartRAM

