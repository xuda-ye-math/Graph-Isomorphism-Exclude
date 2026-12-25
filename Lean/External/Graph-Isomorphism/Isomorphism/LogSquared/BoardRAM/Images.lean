module

public import Isomorphism.LogSquared.BoardRAM.Action
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Recover

@[expose] public section

/-! # Generator images of the shortened board action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Quartic.Large.Linear.Jobs.ChartRAM
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.Quartic.Aligned.Common (viewed_list)



variable (x : Layer) (U : Numbered x.d x.X.s x.X.Q) (S : GeneratorCoset x.X.H)

abbrev presentation := (thin x).numbered U x.q S x.gamma
abbrev boardMap := (Match.board U _).comp ((thin x).image.comp x.q)

theorem presentation_list :
    (presentation x U S).gens.map (presentation x U S).action =
      S.generators.map (boardMap x U) := by
  refine (viewed_list _ _ ((thin x).imageList_eq x.q S) (Match.board U _)).trans ?_
  rw [Match.Motion.imageList,List.map_map]
  rfl

variable (T : GeneratorCoset x.X.H) (he : x.Xtop S = x.Xtop T)

theorem panel_top :
    (presentation x U S).gens.map ((x.upper U T).action.comp ((thin x).panel he).top) =
      (Match.topList x.q S x.π).map U.action := by
  refine (viewed_list _ _ ((thin x).imageList_eq x.q S)
    (U.action.comp (MonoidHom.fst _ _))).trans ?_
  rw [Match.Motion.imageList,Match.topList,List.map_map,List.map_map]
  rfl

theorem panel_moves :
    (presentation x U S).gens.map ((thin x).panel he).action = S.generators.map (symbol x) := by
  refine (viewed_list _ _ ((thin x).imageList_eq x.q S) (MonoidHom.snd _ _)).trans ?_
  rw [Match.Motion.imageList,List.map_map]
  rfl



namespace Read

variable {x : α → Layer} (h : Control Γ x)

include h

variable (U : ∀ i, Numbered (x i).d (x i).X.s (x i).X.Q)
    (hu : ∀ i, (U i).action = (x i).X.top)
include hu

variable (S : ∀ i, GeneratorCoset (x i).X.H)
    (hs : PermList Γ (fun i => (S i).generators.map (x i).X.cover))
include hs

theorem boardList : PermList Γ (fun i => (S i).generators.map (boardMap (x i) (U i))) := by
  have ht := h.projection U hu S hs
  have ha : PermList Γ (fun i => (S i).generators.map
      ((U i).action.comp ((x i).π.comp (x i).q))) := by
    apply Word.congr ht
    intro i
    simp only [Match.topList,List.map_map]
    rfl
  exact First.Quartic.Inflation.Affine.Principal.SumRows.join (fun i => (S i).generators)
    (fun i => (U i).action.comp ((x i).π.comp (x i).q)) (fun i => symbol (x i))
    h.data.topDegree (h.size.mul (span h)) ha (marks h (fun i => (S i).generators) hs)

theorem presentation : PermList Γ (fun i => (presentation (x i) (U i) (S i)).gens.map
    (presentation (x i) (U i) (S i)).action) :=
  Word.congr (boardList h U hu S hs) (fun i =>
    congrArg (Codec.permutation _).list.put (presentation_list (x i) (U i) (S i)).symm)

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
