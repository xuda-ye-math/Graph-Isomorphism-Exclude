module

public import GITheory.LogSquared.Classical.PolarFrame

@[expose] public section

/-!
# The spare shear fixes both active rows
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
variable {V : Type u} [AddCommGroup V] [Module F V] {R : QuadraticForm F V}

namespace Frame
variable (A : Frame Q R) [Finite F] [Finite W]
    (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ Module.finrank F W)
noncomputable section

omit [Finite F] [Finite W] in
theorem perp : polar Q A.x.u A.y.u = 0 := ((A.x.mem_rest _).mp A.xy).1

omit [Finite F] [Finite W] in
theorem perpX (v : V) : polar Q A.x.u (A.i v) = 0 := ((A.x.mem_rest _).mp (A.px v)).1

omit [Finite F] [Finite W] in
theorem perpY (v : V) : polar Q A.y.u (A.i v) = 0 := ((A.y.mem_rest _).mp (A.py v)).1

theorem sx : (A.s hq hd).val A.x.u = A.x.u :=
  (A.rowS hq hd).fix ((polar_comm Q _ _).trans A.perp) (by
    rw [polar_neg_left,((A.z.mem_rest _).mp A.zx).2,neg_zero])

theorem sy : (A.s hq hd).val A.y.u = A.y.u :=
  (A.rowS hq hd).fix (by rw [polar_self,A.y.left,smul_zero]) (by
    rw [polar_neg_left,((A.z.mem_rest _).mp A.zy).2,neg_zero])

theorem sz : (A.s hq hd).val A.z.u = A.z.u + A.y.u := by
  simp [(A.rowS hq hd) A.z.u,polar_comm Q A.y.u A.z.u,
    ((A.z.mem_rest _).mp A.zy).1,polar_comm Q A.z.v A.z.u,A.z.dual]

theorem sv (v : V) : (A.s hq hd).val (A.i v) = A.i v :=
  (A.rowS hq hd).fix (A.perpY v) (by
    rw [polar_neg_left,((A.z.mem_rest _).mp (A.pz v)).2,neg_zero])

theorem gx : (A.g hq hd).val A.x.u = A.x.u + A.y.u := by
  simp [(A.rowG hq hd) A.x.u,polar_comm Q A.y.u A.x.u,
    A.perp,polar_comm Q A.x.v A.x.u,A.x.dual]

theorem gv (v : V) : (A.g hq hd).val (A.i v) = A.i v :=
  (A.rowG hq hd).fix (A.perpY v) (by
    rw [polar_neg_left,((A.x.mem_rest _).mp (A.px v)).2,neg_zero])

theorem shear (t : F) : MulAut.conj (A.s hq hd) (A.spare hq hd t) =
    A.spare hq hd t * A.Z hq hd t := by
  have he := (A.rowR hq hd t).conj (A.s hq hd)
  rw [A.sx,map_smul,A.sz,smul_add] at he
  exact he.unique ((A.rowR hq hd t).sum (A.rowZ hq hd t) A.x.left
    (by rw [polar_smul_right,((A.x.mem_rest _).mp A.xz).1,smul_zero])
    (by rw [polar_smul_right,A.perp,smul_zero]))

end
end Frame

end GI.LogSquared.Classical.Polar
