module

public import GITheory.Group.Height.Outer.PSU.Matrix.Law
public import GITheory.Group.Height.Outer.PSU.Matrix.Weyl

@[expose] public section

/-!
# A central element acts by a scalar on the hyperbolic axes

First commute with a nonidentity root element, then with the Weyl
element interchanging the two axes.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

namespace Recognize

theorem root_action (t : F) (h : Admissible (0 : ι → F) t) (v : V ι F) :
    (shift 0 t h).val v = v + (t*v.1) • (0,0,1) := by
  rw [shift_apply]
  simp [Prod.ext_iff]

theorem skew_admissible {t : F} (ht : star t = -t) :
    Admissible (0 : ι → F) t := by simp [Admissible,ht]

theorem commutes_at {a g : SU ι F} (h : a*g = g*a) (v : V ι F) :
    a.val (g.val v) = g.val (a.val v) :=
  congrArg (fun b : SU ι F => b.val v) h

theorem final_axis {t : F} (ht : t ≠ 0) (had : Admissible (0 : ι → F) t)
    {g : SU ι F} (he : shift 0 t had * g = g * shift 0 t had) :
    g.val (0,0,1) = (g.val (1,0,0)).1 • (0,0,1) := by
  have h := commutes_at he (1,0,0)
  rw [root_action,root_action,map_add,map_smul,← smul_smul] at h
  dsimp only at h
  rw [mul_one] at h
  exact smul_right_injective _ ht (add_left_cancel h.symm)

theorem first_axis {t : F} (ht : t ≠ 0) (hs : star t = -t)
    {g : SU ι F} {c : F} (he : weyl ι t ht hs * g = g * weyl ι t ht hs)
    (hf : g.val (0,0,1) = c • (0,0,1)) :
    g.val (1,0,0) = c • (1,0,0) := by
  have h := commutes_at he (0,0,1)
  have hw : (weyl ι t ht hs).val (0,0,1) = t⁻¹ • (1,0,0) := by
    rw [weyl_apply]
    simp
  rw [hf,map_smul,hw,map_smul,smul_comm c] at h
  exact smul_right_injective _ (inv_ne_zero ht) h.symm

omit [StarRing F] [Fintype ι] in
theorem decompose (t z : F) (v : ι → F) :
    (t,v,z) = t • ((1,0,0) : V ι F) + (0,v,0) + z • (0,0,1) := by
  simp

end Recognize
end GI.Height.OuterBudget.Unitary
