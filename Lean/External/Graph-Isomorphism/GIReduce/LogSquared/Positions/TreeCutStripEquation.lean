module

public import GIReduce.LogSquared.Positions.TreeCutStripCoset

@[expose] public section

/-!
# One affine equation on the trailing columns modulo free corrections
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
open Blocks.Sections
variable (A : Strip F G V W) (ha : Coherent A)
    (x y : R →ₗ[F] V) (b t : W →ₗ[F] V)
variable (c : GeneratorCoset G)
    (hc : c.solutions = labels (coverOf A.left) x.range y.range)

def stripEquation : Equation F (Tail.group c) ((W →ₗ[F] V) ⧸ freeSpace W x.range) where
  linear := (subLinear A ha c).quotient _ (free_stable A ha x y c hc)
  delta g := (freeSpace W x.range).mkQ (runStrip A b g.val - b)
  law := by
    intro g h
    let S := freeSpace W x.range
    change S.mkQ (runStrip A b (g.val*h.val) - b) =
      S.mkQ (trailing A h.val (runStrip A b g.val - b)) + S.mkQ (runStrip A b h.val - b)
    rw [ha.mul,← map_add,map_sub (trailing A h.val)]
    apply congrArg
    change trailing A h.val (runStrip A b g.val) + A.offset h.val - b =
      trailing A h.val (runStrip A b g.val) - trailing A h.val b +
      (trailing A h.val b + A.offset h.val - b)
    abel
  target := (freeSpace W x.range).mkQ (runStrip A t c.rep⁻¹ - b)

theorem strip_fibre [FiniteDimensional F R] :
    fibre (stripEquation A ha x y b t c hc) =
    {g : Tail.group c | g.val*c.rep ∈ stripLabels A x y b t} := by
  ext g
  let S := freeSpace W x.range
  change S.mkQ (runStrip A b g.val - b) = S.mkQ (runStrip A t c.rep⁻¹ - b) ↔
    g.val*c.rep ∈ stripLabels A x y b t
  rw [eq_comm,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
    sub_sub_sub_cancel_right,strip_residual A ha x y b t c hc]

def returnInside [Finite G] {Z : Set G} (hz : Z ⊆ c.solutions)
    (a : Stack.Reply {g : Tail.group c | g.val*c.rep ∈ Z}) : Stack.Reply Z where
  answer := Dispatch.Result.shift (Tail.group c).subtype c.rep a.answer
  sound := by
    rw [Dispatch.Result.shift_exact,a.sound,Dispatch.Result.shifted_hits]
    exact Set.inter_eq_left.mpr hz
  short := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [List.length_map]
    exact (a.short w hw).trans (Subgroup.card_le_card_group _)

end Cut

end Mixed
end GI.LogSquared.Positions
end

