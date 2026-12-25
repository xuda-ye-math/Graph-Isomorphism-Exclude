module

public import Isomorphism.SingleExponential.Auxiliary.History.RecordView

@[expose] public section

/-!
# Recomputing the sections on arbitrary displayed operators

Read the identity translate in each endpoint. On the opposite
side move the recovered value back to the original coordinates
and take the inverse, as in the left family of the equation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Port

variable (q : Port) {C : Subalgebra q.F q.M} (r : Rows C q.t)
    (l : ∀ g, ∃ z : q.Mˣ, q.R.Label q.A g z ∧ z.val ∈ C)

abbrev origin : q.Point := ⟨C,r,1⟩

theorem section_value (g : q.G) :
    (q.origin r).reader.get g = some (inside C ((q.f.sections q.d r l).choose g)) := by
  have e := (q.origin r).reader.total l g
  exact (Option.some_get e).symm.trans (congrArg some (Units.ext rfl))

end Port

namespace Equation

variable (k : Equation) (r : k.Ready)

abbrev startLeft := k.left.origin r.2.val.rows
abbrev startRight := k.right.origin r.2.val.rows.turn

abbrev reverseUnit (g : k.H) : r.1ˣ := back (Units.map
  r.1.mopAlgEquivOp.symm.toAlgHom.toMonoidHom ((r.2.val.targetSection k.d).choose g))

theorem left_selected (g : k.G) : (k.startLeft r).reader.get g =
    some (inside r.1 ((k.leftFamily r).lift g)) :=
  k.left.section_value _ r.2.val.first_full g

theorem right_selected (g : k.H) : (k.startRight r).reader.get g =
    some (turn (inside r.1 (k.reverseUnit r g))) := by
  have a : ∀ g, ∃ z : k.Mᵐᵒᵖˣ, k.R.flip.Label k.B g z ∧ z.val ∈ r.1.op := by
    intro j
    obtain ⟨z,hz,hm⟩ := r.2.val.second_full j
    exact ⟨turn z,hz,hm⟩
  exact (k.right.section_value r.2.val.rows.turn a g).trans (congrArg some (Units.ext rfl))

theorem turn_rows (e : k.g.common = k.f.common.map (opLinearEquiv k.F)) :
    matrix k.f.common r.2.val.rows.list = matrix k.g.common r.2.val.rows.turn.list := by
  rw [e,matrix,matrix,Elimination.rows,Elimination.rows,Rows.turn,List.map_map]
  apply congrArg (Codec.nat.list.list.put)
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,axes,Elimination.values,Coordinates.fromBasis,
    List.map_map,Function.comp_def,Basis.coord_apply]
  rfl

end Equation

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

theorem atLeft : Test Γ (fun i => (k i).left) (fun i => (k i).startLeft (r i)) :=
  ⟨h.left,h.rows,h.left.common.one⟩

theorem atRight : Test Γ (fun i => (k i).right) (fun i => (k i).startRight (r i)) :=
  ⟨h.right,h.rows.congr fun i => (k i).turn_rows (r i) (h.opposite i),h.right.common.one⟩

theorem liftLeft (g : ∀ i, (k i).G)
    (hg : Word Γ (fun i => vector (k i).left.op ((k i).A.action (g i)).val)) :
    Word Γ (fun i => vector ((k i).current (r i)) (((k i).leftFamily (r i)).lift (g i)).val) :=
  h.map.back (fun _ => Subtype.val_injective)
    (fun i => (((k i).leftFamily (r i)).lift (g i)).val)
    (h.atLeft.recover g hg (fun i => inside (r i).1 (((k i).leftFamily (r i)).lift (g i)))
      (fun i => (k i).left_selected (r i) (g i)))

theorem liftRight (g : ∀ i, (k i).H)
    (hg : Word Γ (fun i => vector (k i).right.op ((k i).B.action (g i)).val)) :
    Word Γ (fun i => vector ((k i).current (r i)) (((k i).rightFamily (r i)).lift (g i)).val) := by
  let u := fun i => (k i).reverseUnit (r i) (g i)
  have a := h.atRight.recover g hg (fun i => turn (inside (r i).1 (u i)))
    (fun i => (k i).right_selected (r i) (g i))
  have b := h.opMap.back (fun _ => op_injective.comp Subtype.val_injective)
    (fun i => (u i).val) a
  exact BasisRAM.inverse h.current u b

end RecordView

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
