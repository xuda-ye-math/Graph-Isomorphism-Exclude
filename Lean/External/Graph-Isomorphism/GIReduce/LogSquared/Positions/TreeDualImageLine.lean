module

public import GIReduce.LogSquared.Positions.TreeDualImageCommute

@[expose] public section

/-!
# Read the annihilator orbit as a line over the endomorphism field
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : GI.Vector.Affine.Frame.{0,0} p P d)
    (hs : N.action.Simple) (v w : N.V) (hv : v ≠ 0) (hw : w ≠ 0)
local notation "𝔼" => GI.FiniteAlgebra.LinearRight.commutant (GI.Vector.Affine.Frame.action N) (GI.Vector.Affine.Frame.opBasis N)
local notation "field₀" => IsField.toField (GI.Vector.Affine.Frame.endomorphism_field N hs (nontrivial_of_ne v 0 hv))

include hs hv in
def lineAction : let _ : Field 𝔼 := field₀
                 LinearRight 𝔼 N.G N.V := by
  let _ : Field 𝔼 := field₀
  exact {
    act g := { toFun := N.action.act g
               map_add' := map_add _
               map_smul' := fun c z => N.action.commute_at N.opBasis c g z }
    act_one := N.action.act_one
    act_mul := N.action.act_mul }

include hs hv in
theorem axis_order (z u : N.V) (hz : z ≠ 0) :
    let _ : Field 𝔼 := field₀
    rowSpan 𝔼 [u] ≤ rowSpan 𝔼 [z] ↔
      N.action.annihilator z ≤ N.action.annihilator u := by
  let _ : Field 𝔼 := field₀
  dsimp only
  rw [Cut.axis_span,Cut.axis_span,Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton]
  exact ⟨N.action.line_le N.opBasis z u, N.action.ann_le_line N.opBasis hs hz⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

