module

public import GIE.Scalars.Eigen
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # The faithful permutation cocycle on pairs of letters -/

noncomputable section
namespace GIE.Scalars

open GI GI.FiniteAlgebra Equiv
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable {b : ℕ}

variable (ρ : G →* Perm (Fin b)) (p : ℕ) [Fact p.Prime]

abbrev Indices (b : ℕ) := Fin b × Fin b
abbrev Plane (p b : ℕ) := Indices b → ZMod p

def rows : LinearRight (ZMod p) G (Plane p b) where
  act g := {
    toFun := fun v x => v (ρ g x.1,x.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  act_one v := by funext x; simp
  act_mul g h v := by funext x; simp

def diagonal : Plane p b := fun x => if x.1 = x.2 then 1 else 0

def displacement (g : G) := (rows ρ p).act g (diagonal p) - diagonal p

theorem cocycle : (rows ρ p).Cocycle (displacement ρ p) := by
  intro g h
  rw [displacement,displacement,displacement,LinearRight.act_mul,map_sub,sub_add_sub_cancel]

theorem detects (faithful : Function.Injective ρ) (g : G)
    (h : displacement ρ p g = 0) : g = 1 := by
  apply faithful
  rw [map_one]
  apply Perm.ext
  intro x
  have e := congrFun (sub_eq_zero.mp h) (x,x)
  change diagonal p (ρ g x,x) = diagonal p (x,x) at e
  simpa [diagonal] using e

variable (σ : MulAut G) (s : Perm (Fin b))
  (norm : ∀ g, ρ (σ g) = s⁻¹ * ρ g * s)

include norm in
theorem rotate (g : G) (v : Plane p b) :
    turn (s.prodCongr s) ((rows ρ p).act g v) =
      (rows ρ p).act (σ g) (turn (s.prodCongr s) v) := by
  funext x
  change v (ρ g (s x.1),s x.2) = v (s (ρ (σ g) x.1),s x.2)
  simp [norm]

def indexRecord (faithful : Function.Injective ρ) (h : ∀ g, ρ (σ g) = s⁻¹ * ρ g * s) :
    Record (ZMod p) G (Indices b) where
  a := rows ρ p
  s := s.prodCongr s
  σ := σ
  δ := displacement ρ p
  compat := rotate ρ p σ s h
  cocycle := cocycle ρ p
  inject := detects ρ p faithful
  moves g := by
    have same : turn (s.prodCongr s) (diagonal p : Plane p b) = diagonal p := by
      funext x
      simp [turn,diagonal]
    rw [displacement,displacement,Record.sub,rotate ρ p σ s h,same]

include norm in
theorem pair_period {E : Type} [Field E] (faithful : Function.Injective ρ) (f : G → E)
    (c : E) (add : ∀ x y, f (x*y) = f x + f y) (eqn : ∀ x, f (σ x) = c*f x)
    (primary : IsPGroup p G) (nz : ∃ x, f x ≠ 0) :
    ∃ j : ℕ, 0 < j ∧ j ≤ b*b ∧ c^j = 1 := by
  have h := (indexRecord ρ p σ s faithful norm).period_bound f c add eqn primary
    (by rw [Nat.card_eq_fintype_card,ZMod.card]) nz
  simpa only [Indices,Fintype.card_prod,Fintype.card_fin] using h

end GIE.Scalars
