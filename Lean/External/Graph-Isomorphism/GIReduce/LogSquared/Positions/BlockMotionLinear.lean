module

public import GIReduce.LogSquared.Positions.BlockMotionCross

@[expose] public section

/-!
# A block transporter is semilinear for the prescribed center arrow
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

theorem times_scalar {k : Type} [Field k] {c e : ℕ} (x : Arrays k c e) (a : k) :
    x * Matrix.scalar (Fin e) a = a • x := by
  ext l r
  rw [Matrix.scalar_apply,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem cross_add (i j : Fin P.n) (g : G) (x y : R.Block i) :
    R.cross i j g (x+y) = R.cross i j g x + R.cross i j g y := by
  simp only [cross,put,Pi.single_add,map_add,Pi.add_apply]

include h in
theorem cross_smul (a : P.D.K i) (x : R.Block i) :
    R.cross i j g (a • x) =
      P.D.arrow i j (QuotientGroup.mk' N g) h a • R.cross i j g x := by
  have ht {k : Type} [Field k] (m : ℕ) (b : k) :
      (Matrix.scalar (Fin m) b).transpose = Matrix.scalar _ b := by
    rw [Matrix.scalar_apply,Matrix.diagonal_transpose]
  rw [← times_scalar,R.cross_mul h,ht,P.scalar,ht,times_scalar]

variable (i)
def localLinear (g : P.localGroup i) : MatrixLift (P.D.K i) (R.copies i) (P.d i) :=
  LinearEquiv.ofBijective
    (show R.Block i →ₗ[P.D.K i] R.Block i from
      { toFun := R.cross i i g.val
        map_add' := R.cross_add i i g.val
        map_smul' := by
          intro a x
          rw [R.cross_smul (P.locked i g).choose,(P.locked i g).choose_spec]
          rfl })
    ⟨R.cross_inj (P.locked i g).choose,R.cross_onto (P.locked i g).choose⟩

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

