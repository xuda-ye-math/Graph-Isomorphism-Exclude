module

public import GITheory.Auxiliary.SingleExponential.Components.Endpoints
public import GITheory.Auxiliary.SingleExponential.Operators.Family

@[expose] public section

/-!
# Conjugation on the projected coefficient algebras

The local formula uses a section, a correction and the pullback
between corners. On the ambient algebra it is simply conjugation
by the physical witness, including its movement factor. This also
transports singular solutions of the homogeneous equation.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.Residue.Family

open GI.Auxiliary.SingleExponential.Components GI.Auxiliary.SingleExponential.Operators

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    (P : Family F G W) {g : G} {i j : P.Center} {p : Wˣ}

def bring (e : P.labels.act i g = j) (hp : P.allows g p) (a : Corner j) : Corner i :=
  (P.correction i hp).val * P.motion.pull e a * ((P.correction i hp)⁻¹).val

theorem bring_surjective (e : P.labels.act i g = j) (hp : P.allows g p) :
    Function.Surjective (P.bring e hp) := by
  intro a
  let v := P.correction i hp
  refine ⟨(P.motion.pull e).symm ((v⁻¹).val * a * v.val),?_⟩
  rw [bring,AlgEquiv.apply_symm_apply]
  change v.val * ((v⁻¹).val * a * v.val) * (v⁻¹).val = a
  rw [← mul_assoc,Units.mul_inv_cancel_left,mul_assoc,Units.mul_inv,mul_one]

theorem bring_val (e : P.labels.act i g = j) (hp : P.allows g p) (a : Corner j) :
    (P.bring e hp a).val.val = p.val * a.val.val * (p⁻¹).val := by
  have he : P.labels.act j g⁻¹ = i := by rw [← e,P.labels.act_inv]
  have ht : j.val.val * (p⁻¹).val = (p⁻¹).val * i.val.val := by
    rw [P.slide (P.inverse hp)]
    exact congrArg ((p⁻¹).val * ·) (congrArg (fun k : P.Center => k.val.val) he)
  have m : a.val.val * j.val.val = a.val.val :=
    congrArg Subtype.val ((Subsemigroup.mem_corner_iff j.property.1).mp a.property).2
  have fix := Endpoints.fixed (F := F) j a
  unfold bring
  change (project F i (P.adjust hp).val *
    transport (P.conjugate g) (P.carried e) a *
    project F i ((P.adjust hp)⁻¹).val).val.val = _
  rw [← fix,transport_project,← map_mul,← map_mul,fix,project_apply]
  change ((p * (P.lift g)⁻¹).val *
    ((P.lift g).val * a.val.val * ((P.lift g)⁻¹).val) *
    ((p * (P.lift g)⁻¹)⁻¹).val) * i.val.val = _
  simp only [mul_inv_rev,inv_inv,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left]
  rw [← ht,← mul_assoc a.val.val,m]

end GI.Auxiliary.Residue.Family

namespace GI.Auxiliary.SingleExponential.Components.Endpoints

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {z w : Address P R}
    {g : G} {p r : Wˣ}

omit [Finite W] in
private theorem change_pair (u v a b : W) (h : u * p.val = r.val * v) :
    (r.val * b * (r⁻¹).val) * u = u * (p.val * a * (p⁻¹).val) ↔ b * v = v * a := by
  rw [← p.mul_left_inj]
  simp only [mul_assoc,Units.inv_mul,mul_one]
  rw [h,Units.inv_mul_cancel_left,← mul_assoc u p.val,h,mul_assoc,r.mul_right_inj]

theorem first (e : (motion P R).act z g = w) : R.labels.act z.1 g = w.1 :=
  congrArg Prod.fst e

theorem second (e : (motion P R).act z g = w) : P.labels.act z.2 g = w.2 :=
  congrArg Prod.snd e

theorem transport (e : (motion P R).act z g = w)
    (h : Pass P R (cut P R z x) (cut P R w y) g p r) (b : Corner w.1) (a : Corner w.2) :
    (R.bring (first e) h.left b).val.val * cut P R z x =
      cut P R z x * (P.bring (second e) h.right a).val.val ↔
      b.val.val * cut P R w y = cut P R w y * a.val.val := by
  rw [R.bring_val,P.bring_val]
  exact change_pair _ _ _ _ h.eq

end GI.Auxiliary.SingleExponential.Components.Endpoints
