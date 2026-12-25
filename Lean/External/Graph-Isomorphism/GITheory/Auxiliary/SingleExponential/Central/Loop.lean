module

public import GITheory.Auxiliary.SingleExponential.Central.Travel
public import GITheory.Auxiliary.SingleExponential.Central.Genuine

@[expose] public section

/-!
# A projective representation at a field-fixed origin

The transport on the second coordinates becomes linear on every return
fixing the field. Its matrix is recovered in exactly the standard order
used for the reciprocal representation.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

namespace Prescription

variable (P : Prescription F G I)

theorem δ_eq {i j : I} {g h : G} (a : P.ρ.act i g = j) (b : P.ρ.act i h = j)
    (e : g = h) : P.δ a = P.δ b := by subst h; rfl

structure Loop (H : Type) [Group H] where
  i : I
  lift : H →* G
  fixed : ∀ h, P.ρ.act i (lift h) = i
  trivial : ∀ h x, P.σ (fixed h) x = x

namespace Loop

open GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

variable {H : Type} [Group H] {P : Prescription F G I} (B : P.Loop H)

abbrev D := Fin (P.d B.i)
abbrev L := P.K B.i

def data (h : H) := P.δ (B.fixed h)

theorem one : B.data 1 = 1 := by
  rw [data,P.δ_eq _ (P.ρ.act_one B.i) (map_one B.lift),P.δ_one]

theorem multiply (g h : H) : ∃ c : B.Lˣ, B.data g * B.data h = c.val • B.data (g*h) := by
  obtain ⟨c,hc⟩ := P.δ_mul (B.fixed g) (B.fixed h)
  have hm : (B.data g).map (P.σ (B.fixed h)) = B.data g := Matrix.ext fun _ _ => B.trivial h _
  refine ⟨c,?_⟩
  rw [← hm]
  rw [P.δ_eq (chain (B.fixed g) (B.fixed h)) (B.fixed (g*h)) (map_mul B.lift g h).symm] at hc
  exact hc

theorem inverse (g : H) : ∃ A : Matrix B.D B.D B.L, B.data g * A = 1 := by
  obtain ⟨c,hc⟩ := B.multiply g g⁻¹
  refine ⟨(c⁻¹).val • B.data g⁻¹,?_⟩
  rw [Matrix.mul_smul,hc,mul_inv_cancel,B.one,smul_smul,Units.inv_mul,one_smul]

def matrix (g : H) : GL B.D B.L :=
  ⟨B.data g,(B.inverse g).choose,(B.inverse g).choose_spec,
    mul_eq_one_comm.mp (B.inverse g).choose_spec⟩

def projective : ProjectiveRight B.L H (B.D → B.L) where
  act g := asEquiv (Rows.action (B.matrix g))
  act_mul g h := by
    obtain ⟨c,hc⟩ := B.multiply g h
    refine ⟨c⁻¹,fun v => ?_⟩
    change v ᵥ* B.data (g*h) = (c⁻¹).val • ((v ᵥ* B.data g) ᵥ* B.data h)
    rw [vecMul_vecMul,hc,vecMul_smul,smul_smul,Units.inv_mul,one_smul]

theorem projective_apply (g : H) (v : B.D → B.L) :
    B.projective.act g v = v ᵥ* B.data g := rfl

theorem normalized (v : B.D → B.L) : B.projective.act 1 v = v := by
  rw [projective_apply,B.one,vecMul_one]

theorem display (g : H) :
    Rows.display (Pi.basisFun B.L B.D) (rowUnit (B.projective.act g)) = B.matrix g := by
  apply Units.ext
  ext i j
  rw [Rows.display_entry]
  change (Pi.basisFun B.L B.D).repr (B.projective.act g ((Pi.basisFun B.L B.D) i)) j = _
  rw [Pi.basisFun_repr,Pi.basisFun_apply,projective_apply,single_one_vecMul]
  rfl

theorem ordinary (g : H) (A : P.Free B.i B.i) (v : P.Block B.i) :
    P.tensor (B.fixed g) A v = v ᵥ* (A ⊗ₖ (B.matrix g).val) := by
  rw [P.apply,show P.σ (B.fixed g) ∘ v = v from funext fun _ => B.trivial g _]
  rfl

end Loop

end Prescription
end GI.Auxiliary.SingleExponential.Central
