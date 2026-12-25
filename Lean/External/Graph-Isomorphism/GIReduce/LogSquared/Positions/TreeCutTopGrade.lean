module

public import GIReduce.LogSquared.Positions.TreeCutTopMap

@[expose] public section

/-!
# A grade from ring charts and a triangular description of section moves
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections MulOpposite
variable {C F G : Type} [Ring C] [Field F] [Group G] [Algebra F C] [Module.Finite F C]
    (M : Layer Cᵐᵒᵖ F G)
variable [Finite F] [Finite G]
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {J : Type}
variable (b : J → BlockForm p G) (D : ChartData M b) [DecidableEq J]
variable (w : bandFibre M)

theorem form_equivariant (v : bandFibre M) (h : correctedGroup M) (i : J) :
    bandRead M (fromForm M b D w) (formMap M b D w) ((correctedAction M).act v h) i =
      (blockAction M b D i).act (bandRead M (fromForm M b D w) (formMap M b D w) v i) h := by
  rw [form_read,form_read]
  exact (factor_read M D.π D.o (rowAt M b D) (fun _ => columnEffect) D.mul D.σ D.hσ
    (formula b) D.rep (takeOne M b D) (take_right M b D) i v h).symm

def realizedGrade [Fintype J] (r : List J) (hr : ∀ i, i ∈ r) (hn : r.Nodup)
    (hw : Submodule.span Cᵐᵒᵖ {w.val} = M.right) : Grade p M :=
  presentedGrade M (fromForm M b D w) r hr (blockAction M b D) (form_isolates M b D w)
    D.σ D.hσ (block_rep M b D) (block_kernel M b D) (formMap M b D w)
    (form_equivariant M b D w) w hw (form_read M b D w (bandPoint M)) (form_read M b D w w) hn

end Cut

end Mixed
end GI.LogSquared.Positions
end

