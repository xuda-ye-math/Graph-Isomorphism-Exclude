module

public import GITheory.Auxiliary.SingleExponential.Components.System
public import GITheory.Algebra.Finite.InnerLabels
public import GIModel.Table

@[expose] public section

/-!
# The genuine action of a normalizing family on primitive central idempotents

Products of lifts agree only up to a coefficient unit. That unit
commutes with a central idempotent. The slide identity below therefore
calculates the same label with every permitted choice of physical lift.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Family

open GI.FiniteAlgebra

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    (P : Family F G W)

abbrev Center := Label P.coeff

def send (e : P.Center) (g : G) : P.Center :=
  labelPerm (P.normal g).inverse.change e

theorem slide {g : G} {p : Wˣ} (hp : P.allows g p) (e : P.Center) :
    e.val.val * p.val = p.val * (P.send e g).val.val := by
  obtain ⟨a,ha,rfl⟩ := (P.iff_unit _ _).mp hp
  have he : e.val.val * a.val = a.val * e.val.val :=
    congrArg Subtype.val (e.property.2.1 ⟨a.val,ha⟩)
  change _ = (a*P.lift g).val * (((P.lift g)⁻¹).val * e.val.val * (P.lift g).val)
  rw [Units.val_mul,← mul_assoc,he,mul_assoc,mul_assoc,mul_assoc,Units.mul_inv_cancel_left]

theorem sends {g : G} {p : Wˣ} (hp : P.allows g p) {e f : P.Center} :
    P.send e g = f ↔ e.val.val * p.val = p.val * f.val.val := by
  rw [P.slide hp]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact Subtype.ext (Subtype.ext (Units.mul_right_inj p |>.mp h))

variable [Finite W]

def labels : RightAction G P.Center where
  act := P.send
  act_one e := (P.sends P.identity).mpr (by simp)
  act_mul e g h := by
    apply (P.sends (P.times (P.base g) (P.base h))).mpr
    rw [Units.val_mul,← mul_assoc,P.slide (P.base g),mul_assoc,
      P.slide (P.base h),mul_assoc]

theorem moved {g : G} {p : Wˣ} (hp : P.allows g p) (e : P.Center) :
    (P.labels.act e g).val.val = (p⁻¹).val * e.val.val * p.val := by
  rw [mul_assoc,P.slide hp,Units.inv_mul_cancel_left]
  rfl

theorem fixed_iff {g : G} {p : Wˣ} (hp : P.allows g p) (e : P.Center) :
    g ∈ P.labels.stabilizer e ↔ e.val.val * p.val = p.val * e.val.val :=
  P.sends hp

end GI.Auxiliary.Residue.Family

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]

abbrev Address (P R : Family F G W) := R.Center × P.Center

def cut (P R : Family F G W) (z : Address P R) (x : W) : W :=
  z.1.val.val * x * z.2.val.val

variable [Finite W]

def motion (P R : Family F G W) : RightAction G (Address P R) := R.labels.prod P.labels

theorem cut_pass {P R : Family F G W} {x y : W} {g : G} {p r : Wˣ}
    (h : Pass P R x y g p r) (z : Address P R) :
    Pass P R (cut P R z x) (cut P R ((motion P R).act z g) y) g p r := by
  refine ⟨h.right,h.left,?_⟩
  change z.1.val.val * x * z.2.val.val * p.val =
    r.val * ((R.send z.1 g).val.val * y * (P.send z.2 g).val.val)
  rw [mul_assoc,P.slide h.right,← mul_assoc,mul_assoc z.1.val.val,h.eq,← mul_assoc,
    R.slide h.left,mul_assoc,mul_assoc,mul_assoc]

end GI.Auxiliary.SingleExponential.Components
