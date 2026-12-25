module

public import GITheory.Auxiliary.SingleExponential.Operators.Images
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Linear tables for the semilinear label action

All additive maps are linear over the prime field. On a subgroup
with trivial field motion this table agrees with the native one
after restriction of scalars.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Semi

open GI.Position.Batches Module MulOpposite

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    {σ : G →* K ≃+* K} (ρ : Semi σ V)
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]

def prime : G →* (RowEnd (ZMod p) V)ˣ :=
  MonoidHom.toHomUnits {
    toFun g := op ((ρ.act g).toZModLinearMap p)
    map_one' := row_ext ρ.act_one
    map_mul' g h := row_ext (ρ.act_mul g h) }

theorem prime_apply (g : G) (x : V) : (ρ.prime p g).val.unop x = ρ.act g x := rfl

theorem prime_over [Algebra (ZMod p) K] [IsScalarTower (ZMod p) K V]
    {H : Subgroup G} (h : H ≤ σ.ker) (a : H) :
    (ρ.prime p a).val = ρ.over (ZMod p) h a := rfl

end GI.Auxiliary.SingleExponential.Operators.Semi
