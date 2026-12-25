module

public import GITheory.Group.Linear.Family.Basic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

/-!
# Size of the two commuting rings on an isotypic module

Suppose a ring acts faithfully on a finite direct sum of r copies of
one simple module. Write E for the division ring of endomorphisms of
that simple module, and s for its dimension over E. The acting ring
has order at most |E|^(s²), whereas the commuting ring has order
|E|^(r²). At least one of them has order at most |E|^(rs), the size
of the whole module.
-/

namespace GI.Linear.Balance

open Module

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]

theorem centralizer_card {r : ℕ} (e : V ≃ₗ[R] (Fin r → W)) :
    Nat.card (End R V) = Nat.card (End R W) ^ (r*r) := by
  let f := e.conjRingEquiv.trans (endVecRingEquivMatrixEnd (Fin r) R W)
  rw [Nat.card_congr f.toEquiv,Matrix.card_matrix,Nat.card_fin]

def act (R W : Type*) [Ring R] [AddCommGroup W] [Module R W] (a : R) :
    End (End R W) W where
  toFun w := a • w
  map_add' _ _ := smul_add _ _ _
  map_smul' f w := (f.map_smul a w).symm

theorem act_injective [FaithfulSMul R V] {r : ℕ} (e : V ≃ₗ[R] (Fin r → W)) :
    Function.Injective (act R W) := by
  intro a b he
  apply eq_of_smul_eq_smul (α := V)
  intro v
  apply e.injective
  rw [map_smul,map_smul]
  exact funext (fun i => DFunLike.congr_fun he (e v i))

theorem balance [FaithfulSMul R V] [Finite W] [IsSimpleModule R W] {r : ℕ}
    (e : V ≃ₗ[R] (Fin r → W)) :
    Nat.card R ≤ Nat.card V ∨ Nat.card (End R V) ≤ Nat.card V := by
  classical
  let E := End R W
  let : Finite E := Finite.of_injective (fun f : E => (f : W → W))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let : Module.Finite E W := Module.Finite.of_finite
  let s := finrank E W
  have hv : Nat.card V = Nat.card W ^ r := by
    rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin]
  rcases le_total s r with h|h
  · left
    let b := Module.finBasis E W
    let f (a : R) (i : Fin s) := act R W a (b i)
    have hi : Function.Injective f :=
      fun _ _ he => act_injective e (b.ext (congrFun he))
    have hh := Nat.card_le_card_of_injective f hi
    rw [Nat.card_fun,Nat.card_fin] at hh
    rw [hv]
    exact hh.trans (Nat.pow_le_pow_right Nat.card_pos h)
  · right
    rw [centralizer_card e,hv,natCard_eq_pow_finrank (K := E) (V := W),← pow_mul]
    exact Nat.pow_le_pow_right (show 0 < Nat.card E from Nat.card_pos) (Nat.mul_le_mul_right _ h)

theorem of_component [FaithfulSMul R V] [Finite V] (S : Submodule R V)
    [IsSimpleModule R S] (h : isotypicComponent R V S = ⊤) :
    Nat.card R ≤ Nat.card V ∨ Nat.card (End R V) ≤ Nat.card V := by
  have : IsSemisimpleModule R V :=
    IsSemisimpleModule.congr (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ h.symm))
  let : Module.Finite R V := Module.Finite.of_finite
  obtain ⟨r,⟨e⟩⟩ := (IsIsotypicOfType.of_isotypicComponent_eq_top h).linearEquiv_fun
  exact balance e

end GI.Linear.Balance
