module

public import GITheory.Auxiliary.SingleExponential.Components.Ideals.Transfer
public import GITheory.Auxiliary.SingleExponential.Operators.Motion

@[expose] public section

/-!
# Composition of corrected transports

The twist in the product of two corrections precisely cancels the
defect of the two pullbacks. In particular the identity correction
acts trivially, even for a non-normalized section.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Ideals

open GI.Auxiliary.SingleExponential.Operators

variable {F G I Z : Type*} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type*} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (M : Motion F ρ C) {i j k : I} {g h : G}

theorem carry_product (p : ρ.act i g = j) (q : ρ.act j h = k) (a : (C i)ˣ) (b : (C j)ˣ)
    (x : C k) :
    carry (M.pull (chain p q)) (M.mul p q a b) x =
      carry (M.pull p) a (carry (M.pull q) b x) := by
  have he : M.pull p (carry (M.pull q) b x) =
      (M.send p b).val * M.pull p (M.pull q x) * ((M.send p b)⁻¹).val := by
    rw [carry_apply,map_mul,map_mul,← map_inv]
    rfl
  rw [← (M.mul p q a b).mul_left_inj,carry_apply,mul_assoc,Units.inv_mul,mul_one,
    carry_apply,he]
  simp only [Motion.mul,Units.val_mul,mul_assoc,Units.inv_mul_cancel_left,M.pull_comp]

theorem carry_identity (i : I) (x : C i) :
    carry (M.pull (ρ.act_one i)) (M.unit i) x = x := by
  apply (carry (M.pull (ρ.act_one i)) (M.unit i)).injective
  simpa only [Motion.unit_mul,one_mul] using
    (carry_product M (ρ.act_one i) (ρ.act_one i) (M.unit i) (M.unit i) x).symm

theorem maps_identity (i : I) (U : Submodule F (C i)) :
    Maps U U (carry (M.pull (ρ.act_one i)) (M.unit i)) := by
  intro x
  rw [carry_identity]

theorem maps_product {U : Submodule F (C i)} {V : Submodule F (C j)}
    {W : Submodule F (C k)} {p : ρ.act i g = j} {q : ρ.act j h = k}
    {a : (C i)ˣ} {b : (C j)ˣ}
    (ha : Maps U V (carry (M.pull p) a)) (hb : Maps V W (carry (M.pull q) b)) :
    Maps U W (carry (M.pull (chain p q)) (M.mul p q a b)) := by
  intro x
  rw [carry_product]
  exact (hb x).trans (ha _)

end GI.Auxiliary.SingleExponential.Components.Ideals
