module

public import Isomorphism.First.Enumeration.Mixed.Evaluation.Cell

@[expose] public section

/-!
# Selecting the marked seed at any visited child
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer GI.Primitive
open GI.Position.Batches.Mixed.Vector.Enumeration

namespace Cell

variable (x : Cell)

abbrev perm := x.board.rank.permCongrHom.toMonoidHom.comp x.node.initialAction.toPerm

theorem prefix_eq : x.node.imageGens.map x.perm = x.R.actual.map x.prefixAct := by
  rw [GI.Position.Batches.Mixed.Node.imageGens,List.map_map]
  apply List.map_congr_left
  intro g _
  apply Equiv.Perm.ext
  intro i
  change x.board.rank (((x.node.A.outer x.node.η).rangeRestrict g).val⁻¹⁻¹
    (x.board.slot i)) = _
  rw [inv_inv]
  rfl

end Cell

namespace Admissible

variable {x : Cell} {s : Scales} (h : Admissible x s) (z : x.base.setup.Job)
    (g : (h.task z).Good)

include g in
theorem inherited (y : z.val.X) :
    ∃ a : x.X, h.guide.anchor a = z.val.R.domain.anchor y ∧
      h.guide.width a = z.val.width h.guide.W.e y := by
  obtain ⟨t,ht⟩ := (show h.guide.Good z.val from g.2).tracked
  exact ⟨t.keep y,ht.1 y,ht.2 y⟩

def path : Selector.Path where
  B := x.board
  C := Cover.board (h.task z)
  P := x.Y.Point
  m := x.points
  v := x.v
  anchor := h.guide.anchor
  key := z.val.R.domain.anchor
  width := h.guide.width
  localWidth := z.val.width h.guide.W.e
  inherited := h.inherited z g

abbrev query : Selector.Query where
  toPath := h.path z g
  G := x.node.initialGroup
  ρ := x.node.initialAction
  gens := x.node.imageGens
  generated := x.node.imageGens_top
  d := (raised s).d
  hd := h.degree.trans (raised_size s)
  sizes := size_class x.node s h.gamma

theorem query_seed : (h.query z g).seed = h.guide.seed z.val := rfl

end Admissible

namespace Roster

variable {α : Type} {Γ : Context α} {x : α → Cell} (r : Roster Γ x)
include r

theorem onPositions : PermList Γ (fun i => (x i).node.imageGens.map (x i).perm) := by
  have hs := Atom.Pointwise.left_list (fun i => (x i).R.actual) (fun i => (x i).prefixAct)
    (fun i => (x i).act) r.positions r.points r.actual
    (fun i g => EqualizerRAM.left (x i).R.positionsDomain (x i).R.domain (x i).v g.val)
  exact Word.congr hs fun i => congrArg (Codec.permutation _).list.put (x i).prefix_eq.symm

end Roster

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM
