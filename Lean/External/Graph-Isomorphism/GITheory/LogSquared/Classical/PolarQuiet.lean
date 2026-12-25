module

public import GITheory.LogSquared.Classical.PolarShear

@[expose] public section

/-!
# Commutation with the spare root and the complementary group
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

theorem rx (t : F) : (A.spare hq hd t).val A.x.u = A.x.u :=
  (A.rowR hq hd t).fix (by rw [polar_self,A.x.left,smul_zero]) (by
    rw [polar_smul_left,((A.z.mem_rest _).mp A.zx).1,smul_zero])

theorem ry (t : F) : (A.spare hq hd t).val A.y.u = A.y.u :=
  (A.rowR hq hd t).fix A.perp (by
    rw [polar_smul_left,((A.z.mem_rest _).mp A.zy).1,smul_zero])

theorem rv (t : F) (v : V) : (A.spare hq hd t).val (A.i v) = A.i v :=
  (A.rowR hq hd t).fix (A.perpX v) (by
    rw [polar_smul_left,((A.z.mem_rest _).mp (A.pz v)).1,smul_zero])

theorem quietX (v : V) : Quiet (A.s hq hd) (A.spare hq hd) (A.X hq hd v) :=
  ⟨(A.rowX hq hd v).stable (A.sx hq hd) (A.sv hq hd v),
    fun t => ((A.rowX hq hd v).stable (A.rx hq hd t) (A.rv hq hd t v)).symm⟩

theorem quietY (v : V) : Quiet (A.s hq hd) (A.spare hq hd) (A.Y hq hd v) :=
  ⟨(A.rowY hq hd v).stable (A.sy hq hd) (A.sv hq hd v),
    fun t => ((A.rowY hq hd v).stable (A.ry hq hd t) (A.rv hq hd t v)).symm⟩

theorem quietZ (r : F) : Quiet (A.s hq hd) (A.spare hq hd) (A.Z hq hd r) :=
  ⟨(A.rowZ hq hd r).stable (A.sx hq hd) (by rw [map_smul,A.sy]),
    fun t => ((A.rowZ hq hd r).stable (A.rx hq hd t) (by rw [map_smul,A.ry])).symm⟩

theorem quietH (h : omegaGroup R) : Quiet (A.s hq hd) (A.spare hq hd) (A.H h) := by
  obtain ⟨hx,_,hy,hz,hf⟩ := A.fixed h
  exact ⟨((A.rowS hq hd).stable hy (by rw [map_neg,hf])).symm,
    fun t => (A.rowR hq hd t).stable hx (by rw [map_smul,hz])⟩

end
end Frame

end GI.LogSquared.Classical.Polar
