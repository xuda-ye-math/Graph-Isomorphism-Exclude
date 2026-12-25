module

public import GIReduce.LogSquared.Positions.TreeCutAxis

@[expose] public section

/-!
# A solvable one-dimensional correction, including the zero source
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (ρ : LinearRight F G V) (v w : V)
open GI.LogSquared.Classical.Natural

variable (c : GeneratorCoset G) (hc : c.solutions = axes ρ v w)

def axisAction : LinearRight F (Tail.group c) (rowSpan F [v]) :=
  (ρ.comap (Tail.group c).subtype).subaction _ (axis_group ρ v w c hc)

include hc in
theorem scale (g : Tail.group c) : ∃ a : F, ρ.act g.val v = a • v := by
  have h : ρ.act g.val v ∈ rowSpan F [v] :=
    (axis_group ρ v w c hc g).le ⟨v,row_mem (by simp),rfl⟩
  rw [axis_span,Submodule.mem_span_singleton] at h
  exact h.imp fun _ e => e.symm

theorem solvable_axis : Group.IsSolvable (axisAction ρ v w c hc).left.range := by
  apply Group.isSolvable_of_comm
  rintro ⟨_,g,rfl⟩ ⟨_,t,rfl⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  apply Subtype.ext
  change ρ.act (g⁻¹).val (ρ.act (t⁻¹).val z.val) = ρ.act (t⁻¹).val (ρ.act (g⁻¹).val z.val)
  have hz := (axis_span F v).le z.property
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨b,hb⟩ := hz
  obtain ⟨a,ha⟩ := scale ρ v w c hc g⁻¹
  obtain ⟨d,hd⟩ := scale ρ v w c hc t⁻¹
  simp only [← hb,map_smul,ha,hd]
  rw [smul_comm d a]

def axisEquation : Equation F (Tail.group c) (rowSpan F [v]) :=
  let T := axisAction ρ v w c hc
  let x : rowSpan F [v] := ⟨v,row_mem (by simp)⟩
  let y : rowSpan F [v] := ⟨_,axis_target ρ v w c hc⟩
  { linear := T
    delta := fun g => T.act g x - x
    law := by
      intro g h
      dsimp only
      rw [T.act_mul,map_sub,sub_add_sub_cancel]
    target := y - x }

theorem axis_equation :
    fibre (axisEquation ρ v w c hc) = Tail.smaller c ρ.vectors v w := by
  ext g
  let x : rowSpan F [v] := ⟨v,row_mem (by simp)⟩
  let y : rowSpan F [v] := ⟨_,axis_target ρ v w c hc⟩
  change (axisAction ρ v w c hc).act g x - x = y - x ↔ ρ.act g.val v = ρ.act c.rep⁻¹ w
  rw [sub_left_inj]
  exact Subtype.ext_iff

end Cut

end Mixed
end GI.LogSquared.Positions
end

