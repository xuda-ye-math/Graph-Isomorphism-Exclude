module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Edge
public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Arc
public import GITheory.Auxiliary.SingleExponential.Components.Leaves

@[expose] public section

/-!
# The correction at the end of an edge

Take the ratio with one independently passing pair. The quotient
lies in the graph of the algebra identification. The resulting
right multiplier works for every choice of the starting unit.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Module

open Arc

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x : W} {z : Address P R}
    (full : Full P R x) (nz : cut P R z x ≠ 0)
variable [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
variable {y : W} {g : G} {p r q t : Wˣ}

def weight (u : Pass P R (cut P R z x) y g q t) : (Corner z.2)ˣ :=
  (unitMap (edge full nz) (R.correction z.1 u.left))⁻¹ * P.correction z.2 u.right

omit [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] in
private theorem quotient (u : Pass P R (cut P R z x) y g q t)
    (hp : P.allows g p) (hr : R.allows g r) :
    Pass P R (cut P R z x) y g p r ↔
      (r * t⁻¹).val * cut P R z x = cut P R z x * (p * q⁻¹).val := by
  constructor
  · exact fun h => (h.mul u.inv).eq.symm
  intro h
  refine ⟨hp,hr,?_⟩
  have e := congrArg (· * q.val) h
  simp only [Units.val_mul,mul_assoc,Units.inv_mul,mul_one,u.eq,Units.inv_mul_cancel_left] at e
  exact e.symm

include full nz

theorem edge_pass (u : Pass P R (cut P R z x) y g q t)
    (hp : P.allows g p) (hr : R.allows g r) :
    Pass P R (cut P R z x) y g p r ↔
      unitMap (edge full nz) (R.correction z.1 hr) * weight full nz u = P.correction z.2 hp := by
  rw [weight,← mul_assoc,← map_inv,← map_mul,← eq_mul_inv_iff_mul_eq,
    R.correction_ratio,P.correction_ratio,← Units.val_inj,Arc.unitMap_apply,← edge_iff]
  let b : R.coeff := ⟨_,(R.quotient hr u.left).1⟩
  let a : P.coeff := ⟨_,(P.quotient hp u.right).1⟩
  change _ ↔ (project F z.1 b).val.val * cut P R z x =
    cut P R z x * (project F z.2 a).val.val
  rw [left_project,right_project]
  exact quotient u hp hr

theorem edge_natural {w : Address P R} (e : (motion P R).act z g = w)
    (nw : cut P R w x ≠ 0)
    (u : Pass P R (cut P R z x) (cut P R w x) g q t) (b : Corner w.1) :
    edge full nz (R.motion.pull (first e) b) * (weight full nz u).val =
      (weight full nz u).val * P.motion.pull (second e) (edge full nw b) := by
  have m := (Endpoints.transport e u b (edge full nw b)).mpr (edge_apply full nw b)
  rw [edge_iff full nz] at m
  let v := unitMap (edge full nz) (R.correction z.1 u.left)
  let a := P.correction z.2 u.right
  change (edge full nz) _ = _ at m
  rw [Family.bring,Family.bring,map_mul,map_mul] at m
  change v.val * edge full nz (R.motion.pull (first e) b) * (v⁻¹).val =
    a.val * P.motion.pull (second e) (edge full nw b) * (a⁻¹).val at m
  have h := congrArg (fun z => (v⁻¹).val * z * a.val) m
  simp only [mul_assoc,Units.inv_mul,Units.inv_mul_cancel_left,mul_one] at h
  change _ * ((v⁻¹).val * a.val) = ((v⁻¹).val * a.val) * _
  rwa [mul_assoc]

end GI.Auxiliary.SingleExponential.Operators.Paths
