module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Incidence
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# The unipotent kernel of a singular flag

On the flag D ≤ D-perpendicular ≤ V, the kernel of the actions on
the three successive factors has displacement of cube zero. This is
a p-group in the defining characteristic.
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open QuadraticMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V} {A B C : Submodule F V}

variable {G : Subgroup (V ≃ₗ[F] V)} {D : Submodule F V}

/-- Perpendicular subspace for the polar form. -/
def perp (Q : QuadraticForm F V) (D : Submodule F V) : Submodule F V :=
  LinearMap.BilinForm.orthogonal Q.polarBilin D

theorem mem_perp {x : V} : x ∈ perp Q D ↔ ∀ y ∈ D, polar Q y x = 0 := Iff.rfl

structure Lowers (Q : QuadraticForm F V) (D : Submodule F V) (g : G) : Prop where
  fixed : ∀ x ∈ D, g.val x = x
  lower : ∀ x ∈ perp Q D, g.val x - x ∈ D
  upper : ∀ x, g.val x - x ∈ perp Q D

namespace Lowers

variable {a b : G}

theorem mul (ha : Lowers Q D a) (hb : Lowers Q D b) : Lowers Q D (a*b) := by
  have he (x : V) : (a*b).val x - x = a.val (b.val x) - b.val x + (b.val x - x) := by
    rw [sub_add_sub_cancel]
    rfl
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun x => ?_⟩
  · change a.val (b.val x) = x
    rw [hb.fixed x hx,ha.fixed x hx]
  · rw [he]
    have hm := (perp Q D).add_mem (hb.upper x) hx
    rw [sub_add_cancel] at hm
    exact D.add_mem (ha.lower _ hm) (hb.lower x hx)
  rw [he]
  exact (perp Q D).add_mem (ha.upper _) (hb.upper x)

theorem inv (ha : Lowers Q D a) : Lowers Q D a⁻¹ := by
  have he (x : V) : (a⁻¹).val x - x = -(a.val (a.val.symm x) - a.val.symm x) := by
    rw [a.val.apply_symm_apply,neg_sub]
    rfl
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun x => ?_⟩
  · exact a.val.symm_apply_eq.mpr (ha.fixed _ hx).symm
  · have hm := (perp Q D).sub_mem hx (ha.upper (a.val.symm x))
    rw [a.val.apply_symm_apply,sub_sub_cancel] at hm
    rw [he]
    exact D.neg_mem (ha.lower _ hm)
  rw [he]
  exact (perp Q D).neg_mem (ha.upper _)

theorem cube (ha : Lowers Q D a) :
    (a.val.toLinearMap - (1 : Module.End F V)) ^ 3 = 0 := by
  apply LinearMap.ext
  intro x
  let z := a.val x - x
  let y := a.val z - z
  change a.val y - y = 0
  exact sub_eq_zero.mpr (ha.fixed _ (ha.lower _ (ha.upper x)))

end Lowers

def flag (G : Subgroup (V ≃ₗ[F] V)) (Q : QuadraticForm F V) (D : Submodule F V) :
    Subgroup G where
  carrier := {g | Lowers Q D g}
  one_mem' := ⟨fun _ _ => rfl,fun x _ => by
    change x-x ∈ D; rw [sub_self]; exact D.zero_mem,fun x => by
    change x-x ∈ perp Q D; rw [sub_self]; exact (perp Q D).zero_mem⟩
  mul_mem' := Lowers.mul
  inv_mem' := Lowers.inv

theorem flag_pgroup [Nontrivial V] {p : ℕ} [Fact p.Prime] [CharP F p] :
    IsPGroup p (flag G Q D) := by
  let _ : CharP (Module.End F V) p :=
    charP_of_injective_ringHom (algebraMap F (Module.End F V)).injective p
  intro a
  have hp : 3 ≤ p^2 := le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  have he (n : ℕ) : a.val.val.toLinearMap ^ n = (a.val^n).val.toLinearMap := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih => rw [pow_succ,pow_succ,ih]; rfl
  have hh := pow_eq_zero_of_le hp (Lowers.cube (show Lowers Q D a.val from a.property))
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _),he,one_pow] at hh
  exact ⟨2,Subtype.ext (Subtype.ext (LinearEquiv.toLinearMap_injective (sub_eq_zero.mp hh)))⟩

end GI.Height.OuterBudget.Quad.Recognize
