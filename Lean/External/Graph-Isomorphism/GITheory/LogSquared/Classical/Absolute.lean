module

public import GITheory.LogSquared.Classical.Discharge
public import GITheory.LogSquared.Classical.Ladder
public import GITheory.LogSquared.Classical.Reader

@[expose] public section

/-!
# Absolute irreducibility of the input projective action

The test refers to the supplied representatives, before choosing
any linear lift. Nontriviality of the extended action follows from
the dimension and absolute irreducibility.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct GI.FiniteAlgebra Natural

variable {G J E X : Type*} [Group G] [Group J] [Field E] [AddCommGroup X] [Module E X]
    (K : Type*) [Field K] [Algebra E K] (Q : ProjectiveRight E J X) (μ : G →* J)

def Absolute : Prop :=
  Simple (fun g => (Q.act (μ g)).baseChange E K X X)

theorem base_scalar (A B : X ≃ₗ[E] X) (c : E) (h : ∀ x, A x = c • B x)
    (x : K ⊗[E] X) :
    A.baseChange E K X X x = algebraMap E K c • B.baseChange E K X X x := by
  induction x with
  | tmul k y =>
    rw [LinearEquiv.baseChange_tmul,LinearEquiv.baseChange_tmul,h,tmul_smul,
      IsScalarTower.algebraMap_smul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]

theorem Absolute.simple (hi : Absolute K Q μ) (τ : G →* (X ≃ₗ[E] X))
    (ha : ∀ g, Align Q μ g (τ g)) : Simple (fun g => extendAction K τ g) := by
  intro S hn hs
  apply hi S hn
  intro g x hx
  obtain ⟨c,hc⟩ := ha g⁻¹
  rw [map_inv,inv_inv] at hc
  rw [base_scalar K _ _ _ hc]
  exact S.smul_mem _ (hs _ _ hx)

theorem simple_moved {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : G →* (V ≃ₗ[K] V)) (hs : Simple (fun g => ρ g)) (hd : 2 ≤ finrank K V) :
    ρ ≠ 1 := by
  have : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  have hi : GI.Linear.Irreducible ρ :=
    ⟨inferInstance,fun S h => or_iff_not_imp_left.mpr (fun hn => hs S hn h)⟩
  exact not_trivial hi hd

end GI.LogSquared.Classical.Twist.Data
