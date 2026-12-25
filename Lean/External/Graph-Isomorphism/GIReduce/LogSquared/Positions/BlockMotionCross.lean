module

public import GIReduce.LogSquared.Positions.BlockMotionChart

@[expose] public section

/-!
# Transport of arbitrary rectangular blocks and their coefficient actions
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
    (R : ArrayChart U P) {i j : Fin P.n} {g : G}
    (h : P.D.W.act i (QuotientGroup.mk' N g) = j)

def cross (i j : Fin P.n) (g : G) (x : R.Block i) : R.Block j :=
  R.coord (U.act g (R.put i x)) j

include h

theorem cross_read (z : Z) :
    R.cross i j g (R.coord z i) = R.coord (U.act g z) j := R.read h z

theorem cross_onto : Function.Surjective (R.cross i j g) := by
  intro y
  obtain ⟨z,hz⟩ := (U.act g).surjective (R.put j y)
  refine ⟨R.coord z i,?_⟩
  rw [R.cross_read h,hz,R.at_put]

theorem cross_inj : Function.Injective (R.cross i j g) := by
  intro x y he
  suffices hh : R.coord (U.act g (R.put i x)) = R.coord (U.act g (R.put i y)) by
    have hm := (U.act g).injective (R.coord.injective hh)
    rw [← R.at_put i x,hm,R.at_put]
  funext l
  by_cases e : l = j
  · subst l
    exact he
  let m := P.D.W.act l (QuotientGroup.mk' N g)⁻¹
  have em : P.D.W.act m (QuotientGroup.mk' N g) = l := P.D.W.inv_act l _
  have ne : m ≠ i := fun q => e (em.symm.trans (by rw [q,h]))
  rw [← R.cross_read em,← R.cross_read em,put,put,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,Pi.single_eq_of_ne ne,
    Pi.single_eq_of_ne ne]

theorem cross_mul (x : R.Block i) (B : P.square i) :
    R.cross i j g (x*B) = R.cross i j g x * (P.move i j g h B.transpose).transpose := by
  obtain ⟨a,rfl⟩ := P.coefficient_onto i B
  have eq : x * P.coefficient i a = R.coord (a • R.put i x) i := by
    rw [R.right,R.at_put]
  rw [eq,R.cross_read h,U.compatible,R.right,Presentation.coefficient,Presentation.coefficient,
    Matrix.transpose_transpose,P.image]
  rfl

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

