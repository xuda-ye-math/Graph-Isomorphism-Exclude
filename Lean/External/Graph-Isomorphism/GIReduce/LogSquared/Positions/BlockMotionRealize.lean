module

public import GIReduce.LogSquared.Positions.BlockMotionCoordinates
public import GIReduce.LogSquared.Positions.TreeCutCornerLayer

@[expose] public section

/-!
# Diagonalization of every radical-annihilated finite module in the prescribed chart
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}

def realize [Finite Z] (P : Presentation p U.twist N)
    (hk : ∀ a ∈ Ring.jacobson A, ∀ z : Z, a • z = 0) : ArrayChart U P := by
  let q := project P.chart
  have ker : RingHom.ker q = Ring.jacobson A :=
    (RingHom.ker_comp_of_injective (Ideal.Quotient.mk _) (f := P.chart.toRingHom)
      P.chart.injective).trans Ideal.mk_ker
  have ha : RingHom.ker q ≤ RingHom.ker (Module.toAddMonoidEnd A Z) := by
    rw [ker]
    intro a h
    rw [RingHom.mem_ker]
    exact AddMonoidHom.ext (hk a h)
  letI := Cut.over q (project_surjective P.chart) Z ha
  let b := blocks P.D.K P.d Z
  refine ⟨count P.D.K P.d Z,
    LinearEquiv.ofBijective (b.toZModLinearMap p) (blocks_bijective P.D.K P.d Z),?_⟩
  intro a z i
  change b (a • z) i = b z i * (q a i).transpose
  rw [← Cut.over_smul q (project_surjective P.chart) Z ha]
  exact blocks_smul P.D.K P.d Z (q a) z i

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

