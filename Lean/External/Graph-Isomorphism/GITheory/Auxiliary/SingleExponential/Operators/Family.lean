module

public import GITheory.Auxiliary.SingleExponential.Operators.Motion
public import GITheory.Auxiliary.SingleExponential.Operators.Corner
public import GITheory.Auxiliary.SingleExponential.Components.Labels

@[expose] public section

/-!
# The motion of a given family of lifts

The local product defect is the projection of the coefficient unit
computed from the three supplied lifts. Thus a correction is obtained by
ordinary division in the ambient algebra followed by a single projection.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.Residue.Family

open GI.Auxiliary.SingleExponential.Components GI.Auxiliary.SingleExponential.Operators

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    (P : Family F G W) {g h : G} {a b : Wˣ}

def conjugate (g : G) : P.coeff ≃ₐ[F] P.coeff :=
  AlgEquiv.ofRingEquiv (f := (P.normal g).change) fun r => Subtype.ext
    (show (P.lift g).val * algebraMap F W r * ((P.lift g)⁻¹).val = algebraMap F W r by
      rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one])

theorem conjugate_apply (g : G) (x : P.coeff) :
    (P.conjugate g x).val = (P.lift g).val * x.val * ((P.lift g)⁻¹).val := rfl

variable [Finite W] {i j : P.Center}

def adjust (ha : P.allows g a) : P.coeffˣ := Projection.restrictUnit P.coeff _ ha

def defect (g h : G) : P.coeffˣ := P.adjust (P.times (P.base g) (P.base h))

def localize (i : P.Center) : P.coeffˣ →* (Corner i)ˣ :=
  Units.map (project F i).toMonoidHom

def correction (i : P.Center) (ha : P.allows g a) : (Corner i)ˣ :=
  P.localize i (P.adjust ha)

theorem correction_val (i : P.Center) (ha : P.allows g a) :
    (P.correction i ha).val.val.val =
      (a * (P.lift g)⁻¹).val * i.val.val := rfl

theorem carried (p : P.labels.act i g = j) : P.conjugate g j.val = i.val := by
  subst j
  apply Subtype.ext
  rw [conjugate_apply, P.moved (P.base g)]
  simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]

private theorem local_mul (g h : G) (x : P.coeff) :
    P.conjugate g (P.conjugate h x) * (P.defect g h).val =
      (P.defect g h).val * P.conjugate (g * h) x := by
  apply Subtype.ext
  change (P.conjugate g (P.conjugate h x)).val * (P.lift g * P.lift h * (P.lift (g*h))⁻¹).val =
    (P.lift g * P.lift h * (P.lift (g*h))⁻¹).val * (P.conjugate (g*h) x).val
  simp only [conjugate_apply, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

private theorem local_cocycle (g h t : G) :
    P.defect g h * P.defect (g*h) t =
      Units.map (P.conjugate g).toMonoidHom (P.defect h t) * P.defect g (h*t) := by
  apply Units.ext
  apply Subtype.ext
  change (P.lift g * P.lift h * (P.lift (g*h))⁻¹).val *
      (P.lift (g*h) * P.lift t * (P.lift (g*h*t))⁻¹).val =
    ((P.lift g).val * (P.lift h * P.lift t * (P.lift (h*t))⁻¹).val * ((P.lift g)⁻¹).val) *
      (P.lift g * P.lift (h*t) * (P.lift (g*(h*t)))⁻¹).val
  simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

private theorem local_identity :
    Units.map (P.conjugate 1).toMonoidHom (P.adjust P.identity) * P.defect 1 1 = 1 := by
  apply Units.ext
  apply Subtype.ext
  change ((P.lift 1).val * (1 * (P.lift 1)⁻¹).val * ((P.lift 1)⁻¹).val) *
    (P.lift 1 * P.lift 1 * (P.lift (1*1))⁻¹).val = 1
  simp only [Units.val_mul, one_mul, mul_assoc,
    Units.inv_mul_cancel_left, Units.mul_inv]

private theorem transport_unit (p : P.labels.act i g = j) (u : P.coeffˣ) :
    Units.map (transport (P.conjugate g) (P.carried p)).toMonoidHom (P.localize j u) =
      P.localize i (Units.map (P.conjugate g).toMonoidHom u) :=
  Units.ext (transport_project _ _ u.val)

def motion : Motion F P.labels Corner where
  pull p := transport _ (P.carried p)
  twist {i _ _ g h} _ _ := P.localize i (P.defect g h)
  unit i := P.correction i P.identity
  pull_comp := by
    intro i j k g h p q x
    obtain ⟨x,rfl⟩ := project_surjective F k x
    change _ * project F i (P.defect g h).val = project F i (P.defect g h).val * _
    rw [transport_project, transport_project, transport_project, ← map_mul, ← map_mul, P.local_mul]
  cocycle := by
    intro i j k l g h t p q r
    rw [P.transport_unit p, ← map_mul, ← map_mul, P.local_cocycle]
  identity := by
    intro i
    rw [correction, P.transport_unit (P.labels.act_one i), ← map_mul, P.local_identity, map_one]

theorem adjust_mul (ha : P.allows g a) (hb : P.allows h b) :
    P.adjust (P.times ha hb) =
      P.adjust ha * Units.map (P.conjugate g).toMonoidHom (P.adjust hb) * P.defect g h := by
  apply Units.ext
  apply Subtype.ext
  change (a * b * (P.lift (g*h))⁻¹).val =
    (a * (P.lift g)⁻¹).val * ((P.lift g).val * (b * (P.lift h)⁻¹).val * ((P.lift g)⁻¹).val) *
      (P.lift g * P.lift h * (P.lift (g*h))⁻¹).val
  simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

theorem correction_mul {k : P.Center} (p : P.labels.act i g = j) (q : P.labels.act j h = k)
    (ha : P.allows g a) (hb : P.allows h b) :
    P.correction i (P.times ha hb) = P.motion.mul p q (P.correction i ha) (P.correction j hb) := by
  rw [correction, P.adjust_mul, map_mul, map_mul, ← P.transport_unit p]
  rfl

theorem correction_ratio (i : P.Center) (ha : P.allows g a) (hb : P.allows g b) :
    P.correction i ha * (P.correction i hb)⁻¹ =
      P.localize i (Projection.restrictUnit P.coeff _ (P.quotient ha hb).1) := by
  rw [correction, correction, ← map_inv, ← map_mul]
  apply congrArg (P.localize i)
  apply Units.ext
  apply Subtype.ext
  change (a * (P.lift g)⁻¹ * (b * (P.lift g)⁻¹)⁻¹).val = (a * b⁻¹).val
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem corrections_injective (ha : P.allows g a) (hb : P.allows g b)
    (he : ∀ i, P.correction i ha = P.correction i hb) : a = b := by
  have e : (P.adjust ha).val = (P.adjust hb).val := by
    apply (cornerEquiv F).injective
    funext i
    rw [cornerEquiv_apply, cornerEquiv_apply]
    exact congrArg Units.val (he i)
  exact mul_right_cancel (show a * (P.lift g)⁻¹ = b * (P.lift g)⁻¹ from
    Units.ext (congrArg Subtype.val e))

theorem corrections_surjective (g : G) (u : ∀ i : P.Center, (Corner i)ˣ) :
    ∃ a, ∃ ha : P.allows g a, ∀ i, P.correction i ha = u i := by
  let v : (∀ i : P.Center, Corner i)ˣ :=
    ⟨fun i => (u i).val, fun i => ((u i)⁻¹).val,
      funext fun i => (u i).val_inv, funext fun i => (u i).inv_val⟩
  let t := Units.map (cornerEquiv F (A := P.coeff)).symm.toMonoidHom v
  let b := Units.map P.coeff.val.toMonoidHom t
  have hb : b.val ∈ P.coeff := t.val.property
  refine ⟨_,P.correct hb g,fun i => ?_⟩
  have he : P.adjust (P.correct hb g) = t := by
    apply Units.ext
    apply Subtype.ext
    change (b * P.lift g * (P.lift g)⁻¹).val = b.val
    rw [mul_inv_cancel_right]
  rw [correction, he]
  apply Units.ext
  change project F i ((cornerEquiv F).symm v.val) = v.val i
  rw [← cornerEquiv_apply, AlgEquiv.apply_symm_apply]

end GI.Auxiliary.Residue.Family
