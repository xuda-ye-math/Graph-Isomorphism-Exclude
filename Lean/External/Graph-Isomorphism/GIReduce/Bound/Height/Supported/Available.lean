module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Supported.Congruence
public import GIReduce.Bound.Height.Rows.Alternating

@[expose] public section

/-!
# Supported blocks on both actual sides of a late row

The cutoff for a row is one below the height of its original slot.
It stays constant under the action of the common top, even when
other rows come from slots of different heights.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Alignment

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)

noncomputable def cutoff (r : x.Row true) := height (x.Parent true r) - 1

theorem cutoff_move (r : x.Row true) (g : x.Q) :
    x.cutoff r = x.cutoff ((x.topRows true).act r g) := by
  obtain ⟨g,rfl⟩ := x.onto g
  rw [x.topRows_act]
  change height (F.Part (x.slot true r)) - 1 =
    height (F.Part (x.slot true ((x.layer true).action.act r g))) - 1
  rw [x.slot_act]
  exact congrArg (· - 1) (height.congr (F.slotIso g.val⁻¹ _))

variable (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A : (x.presented true).Side) (ha : x.Aligned true A)

include main estimates h ha

theorem supported (r : x.Row true) (hm : Marked (A.row r) F.taskPotential) :
    x.IndependentSupport r h (A.row r) :=
  (x.late_side r h main estimates A ha hm.1).resolve_left hm.2.not_ge

theorem row_available (r : x.Row true) :
    Available (A.row r) (x.cutoff r) F.taskPotential := by
  by_cases hm : Marked (A.row r) F.taskPotential
  · obtain ⟨e,_,_,_,b⟩ := x.supported main estimates h A ha r hm
    obtain ⟨ht,hII⟩ := x.late_type r
    have h5 := (by decide : 5 ≤ 9).trans ht
    refine ⟨b.block,?_,b.block_cost h5 (mt (typeI_alt h5 e).mpr hII)
      (Nat.sub_add_cancel (x.parent_height true r)).le
      ((mass.mono (A.row r)).trans (x.row_mass true r)) (F.part_potential _)⟩
    rw [Alignment.cut,ite_eq_left hm]
    rfl
  exact available_low hm

theorem source_available (r : x.Row true) :
    Available (A.presented.Source r) (x.cutoff r) F.taskPotential :=
  Supported.transport (A.identify r).symm (x.row_available main estimates h A ha r)

end GI.Faithful.Ordinary.Frame.RowSource
