module

public import GIReduce.LogSquared.Positions.BlockMotionChunk

@[expose] public section

/-!
# Operations on isolated block matrices and maps between the two ambient quotients
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

namespace ArrayChart
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) (i : Fin P.n) (X : Submodule A Z)

theorem put_add (x y : R.Block i) : R.put i (x+y) = R.put i x + R.put i y := by
  rw [put,Pi.single_add,map_add]
  rfl

theorem put_mul (a : A) (x : R.Block i) :
    R.put i (x * P.coefficient i a) = a • R.put i x := by
  apply R.coord.injective
  funext j
  rw [R.right,put,put,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,Matrix.zero_mul]

theorem put_smul (a : A) (b : P.D.K i) (h : P.coefficient i a = Matrix.scalar _ b)
    (x : R.Block i) : R.put i (b • x) = a • R.put i x := by
  rw [← R.put_mul,h,times_scalar]

end ArrayChart

open Sections
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    [Algebra (ZMod p) A] (M : Layer A (ZMod p) G)

def toTop : band M →ₗ[A] (M.W ⧸ radical A M.W) :=
  (Sections.project (show Sections.cut M.band ≤ radical A M.W from inf_le_left)).domRestrict _

theorem toTop_inj : Function.Injective (toTop M) :=
  faithful inf_le_left (le_of_eq (inf_comm _ _))

abbrev piece (X : Submodule A M.W) := (slice M.band X).submoduleOf (band M)

theorem piece_cyclic {X : Submodule A M.W} {x : M.W} (hx : X = Submodule.span A {x})
    (z : band M) (hz : z ∈ piece M X) :
    ∃ a : A, a • (radical A M.W).mkQ x = toTop M z :=
  Submodule.mem_span_singleton.mp (intoTop_range (B := M.band) hx
    (show toTop M z ∈ (intoTop M.band X).range from ⟨⟨z.val,hz⟩,rfl⟩))

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

