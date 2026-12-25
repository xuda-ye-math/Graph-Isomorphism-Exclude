module

public import GITheory.Auxiliary.SingleExponential.Central.Small
public import GITheory.Auxiliary.SingleExponential.Central.Matrices

@[expose] public section

/-!
# Cancelling a projective multiplier

Use the reciprocal of the scalar on the kernel of the group of matrix
lifts. For two lifts with the same label the change in the original
matrix and in its partner is then given by reciprocal field elements.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : ProjectiveRight F G V) (one : ∀ x, ρ.act 1 x = x)

structure Partner where
  I : Type
  [enum : Fintype I]
  [test : DecidableEq I]
  [inhabited : Nonempty I]
  act : G → GL I F
  identity : act 1 = 1
  rule : ∀ g h, ∃ c : Fˣ, (∀ v, ρ.act (g*h) v = c.val • ρ.act h (ρ.act g v)) ∧
    act (g*h) = Matrix.GeneralLinearGroup.scalar I c⁻¹ * (act g * act h)

attribute [instance] Partner.enum Partner.test Partner.inhabited

namespace Matrices

def coefficient (z : (label ρ one).ker) :=
  (scalar ρ one (MonoidHom.mem_ker.mp z.property)).choose

theorem pushes (z : (label ρ one).ker) (v : V) :
    push v (matrix ρ one z.val) = (coefficient ρ one z).val • v :=
  (scalar ρ one (MonoidHom.mem_ker.mp z.property)).choose_spec v

variable [Nontrivial V]

theorem detect (z : (label ρ one).ker) (c : Fˣ)
    (h : ∀ v, push v (matrix ρ one z.val) = c.val • v) :
    coefficient ρ one z = c := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact Units.ext (smul_left_injective F hv ((pushes ρ one z v).symm.trans (h v)))

def character : (label ρ one).ker →* Fˣ where
  toFun := coefficient ρ one
  map_one' := detect ρ one 1 1 (by intro v; rw [Subgroup.coe_one,map_one,push_one,
    Units.val_one,one_smul])
  map_mul' x y := detect ρ one _ _ (by
    intro v
    rw [Subgroup.coe_mul,map_mul,push_mul,pushes,pushes,Units.val_mul,mul_comm,mul_smul])

def extension : Extension F (group ρ one) G where
  p := label ρ one
  onto := onto ρ one
  central := central ρ one
  χ := (character ρ one)⁻¹

variable (A : Action (extension ρ one))

theorem compare (x y : group ρ one) (e : label ρ one x = label ρ one y) :
    ∃ c : Fˣ, (∀ v, push v (matrix ρ one x) = c.val • push v (matrix ρ one y)) ∧
      A.ρ x = Matrix.GeneralLinearGroup.scalar A.I c⁻¹ * A.ρ y := by
  let z : (label ρ one).ker :=
    ⟨x*y⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,e,mul_inv_cancel])⟩
  have hz : z.val*y = x := inv_mul_cancel_right _ _
  refine ⟨coefficient ρ one z,fun v => ?_,?_⟩
  · rw [← hz,map_mul,push_mul,pushes]
    exact map_smul (asEquiv (matrix ρ one y)) _ _
  · rw [← hz,map_mul,A.prescribed z]
    rfl

def partner : Partner ρ where
  I := A.I
  act g := A.ρ (lift ρ one g)
  identity := by
    have hl : lift ρ one 1 = 1 :=
      Subtype.ext (Prod.ext rfl (Units.ext (row_ext one)))
    rw [hl,map_one]
  rule g h := by
    obtain ⟨c,hc,e⟩ := compare ρ one A (lift ρ one (g*h)) (lift ρ one g * lift ρ one h) rfl
    rw [map_mul] at e
    exact ⟨c,hc,e⟩

end Matrices

theorem inverse [Finite G] [DecidableEq F] {X : Type} [Fintype X] [DecidableEq X]
    (π : G →* Equiv.Perm X) (hπ : Function.Injective π) (one : ∀ x, ρ.act 1 x = x) :
    ∃ C : Partner ρ, Nat.card C.I ≤ 2 ^ (498 * Fintype.card X) := by
  cases subsingleton_or_nontrivial V with
  | inl h =>
    refine ⟨⟨Unit,fun _ => 1,rfl,fun g k => ⟨1,fun v => h.elim _ _,by simp⟩⟩,?_⟩
    change Nat.card Unit ≤ _
    rw [Nat.card_eq_fintype_card,Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by decide)
  | inr h =>
    obtain ⟨A,hA⟩ := small (Matrices.extension ρ one) π hπ
    exact ⟨Matrices.partner ρ one A,hA⟩

end GI.Auxiliary.SingleExponential.Central
