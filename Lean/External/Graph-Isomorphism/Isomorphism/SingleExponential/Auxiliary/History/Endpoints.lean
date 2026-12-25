module

public import Isomorphism.SingleExponential.Auxiliary.History.Start
public import Isomorphism.SingleExponential.Auxiliary.History.Inspect

@[expose] public section

/-!
# Endpoints and spans on the prepared site

Both regular endpoints use the original vector coordinates.
Their common coordinates differ only by the opposite operation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite

section

variable {p n : ℕ} [Fact p.Prime] {M : Type} [Ring M] [Algebra (ZMod p) M]
    (b : Basis (Fin n) (ZMod p) M)

theorem turned (l : List M) :
    matrix (b.map (opLinearEquiv (ZMod p))) (l.map (opLinearEquiv (ZMod p)).toLinearMap) =
      matrix b l := by
  rw [matrix,matrix,Elimination.rows,Elimination.rows,List.map_map]
  apply congrArg (Codec.nat.list.list.put)
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,axes,Elimination.values,Coordinates.fromBasis,
    List.map_map,Function.comp_def,Basis.coord_apply]
  rfl

theorem returned (l : List Mᵐᵒᵖ) :
    matrix (b.map (opLinearEquiv (ZMod p))) l =
      matrix b (l.map (opLinearEquiv (ZMod p)).symm.toLinearMap) := by
  rw [matrix,matrix,Elimination.rows,Elimination.rows,List.map_map]
  apply congrArg (Codec.nat.list.list.put)
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,axes,Elimination.values,Coordinates.fromBasis,
    List.map_map,Function.comp_def,Basis.coord_apply]
  rfl

end

section

variable {w : Site} (t : w.Prepared)

abbrev leftPort : HistoryRAM.Port where
  p := w.j.p
  V := w.j.V
  M := t.M
  G := t.route.cut.L.group
  A := t.route.cut.left
  R := t.model
  n := w.j.n
  t := t.initialRank
  f := t.first

abbrev rightPort : HistoryRAM.Port where
  p := w.j.p
  V := w.j.V
  M := t.Mᵐᵒᵖ
  G := t.route.cut.R.group
  A := t.route.cut.right
  R := t.model.flip
  n := w.j.n
  t := t.initialRank
  f := t.second

end

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} (h : Visible Γ w t)
include h

theorem left : HistoryRAM.Visible Γ (fun i => (t i).leftPort) :=
  ⟨h.route.board.left,h.common.live.first,h.common.live.second,h.read,
    h.route.board.source,h.route.board.l⟩

theorem right : HistoryRAM.Visible Γ (fun i => (t i).rightPort) :=
  ⟨h.route.board.right,h.common.live.second,h.common.live.first,h.other,
    h.route.board.source,h.route.board.r⟩

theorem algebra : Nonunit.Visible Γ (fun i => (t i).first.common) := h.left.common

end Visible

namespace Stored

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} {C : ∀ i, Subalgebra (ZMod (w i).j.p) (t i).M}
    {u : ∀ i, (t i).History (C i)} (a : Stored Γ w t u) (h : Visible Γ w t)
include h a

theorem first : Word Γ (fun i => matrix (t i).first.common (u i).leftRows.list) :=
  h.left.span _ a.rows _ a.left

theorem second : Word Γ (fun i => matrix (t i).first.common (u i).rightRows.list) := by
  have b := h.right.span (fun i => (u i).rows.turn)
    (a.rows.congr fun i => (turned (t i).first.common (u i).rows.list).symm)
    (fun i => (u i).second) a.right
  exact b.congr fun i => returned (t i).first.common _

theorem intersection :
    Word Γ (fun i => matrix (t i).first.common (u i).intersectionRows.list) :=
  (BasisRAM.Map.identity h.read.source).slice _ (a.second h) _ (a.first h)

end Stored

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
