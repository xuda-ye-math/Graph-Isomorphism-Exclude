module

public import GIReduce.LogSquared.Positions.BlockMotionLock

@[expose] public section

/-!
# Isolation in a rectangular realization of the semisimple module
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

structure ArrayChart (U : Sections.Cover A (ZMod p) G Z) (P : Presentation p U.twist N) where
  copies : Fin P.n → ℕ
  coord : Z ≃ₗ[ZMod p] ∀ i, Arrays (P.D.K i) (copies i) (P.d i)
  right : ∀ a z i, coord (a • z) i = coord z i * P.coefficient i a

namespace ArrayChart
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) {i j : Fin P.n} {g : G}
    (h : P.D.W.act i (QuotientGroup.mk' N g) = j)

abbrev Block (i : Fin P.n) := Arrays (P.D.K i) (R.copies i) (P.d i)

def put (i : Fin P.n) (x : R.Block i) : Z := R.coord.symm (Pi.single i x)

theorem at_put (i : Fin P.n) (x : R.Block i) : R.coord (R.put i x) i = x := by
  rw [put,LinearEquiv.apply_symm_apply,Pi.single_eq_same]

theorem mask (i : Fin P.n) (a : A) (ha : project P.chart a = Pi.single i 1)
    (z : Z) : a • z = R.put i (R.coord z i) := by
  apply R.coord.injective
  rw [put,LinearEquiv.apply_symm_apply]
  funext l
  rw [R.right,Presentation.coefficient,ha]
  by_cases he : l = i
  · subst l
    rw [Pi.single_eq_same,Pi.single_eq_same,Matrix.transpose_one,Matrix.mul_one]
  · rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne he,Matrix.transpose_zero,Matrix.mul_zero]

include h in
theorem read (z : Z) :
    R.coord (U.act g (R.put i (R.coord z i))) j = R.coord (U.act g z) j := by
  obtain ⟨a,ha⟩ := project_surjective P.chart (Pi.single i 1)
  have he := P.image i j g h a
  rw [ha,Pi.single_eq_same,map_one] at he
  rw [← R.mask i a ha,U.compatible,R.right,Presentation.coefficient,
    ← he,Matrix.transpose_one,Matrix.mul_one]

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

