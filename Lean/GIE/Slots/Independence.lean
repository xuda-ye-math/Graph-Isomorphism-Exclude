module

public import GITheory.Group.Semisimple.Scalars
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Independent scalar conjugators in coprime characteristic

Averaging isolates each scalar inside the endomorphism algebra. No
choice of additive characters or extension of the coefficient field
is needed. The conjugators need not form a subgroup.
-/

noncomputable section

namespace GIE.Slots

open Finset Module

variable {K R I : Type*} [Field K] [Ring R] [Algebra K R]

theorem isolated {x : I → R} (L : I → R →ₗ[K] R)
    (diag : ∀ i, L i (x i) ≠ 0) (off : ∀ i j, i ≠ j → L i (x j) = 0) :
    LinearIndependent K x := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (L i) hg
  rw [map_sum,map_zero,sum_eq_single_of_mem i hi,map_smul] at h
  · exact (smul_eq_zero.mp h).resolve_right (diag i)
  · intro j _ hji
    rw [map_smul,off i j (Ne.symm hji),smul_zero]

variable {F : Type*} [Field F] [Fintype F]

def average (K : Type*) [Field K] [Algebra K R] (U : F → R) (b : F) : R →ₗ[K] R where
  toFun M := ∑ x, U (-b*x) * M * U x
  map_add' M N := by simp only [mul_add,add_mul,sum_add_distrib]
  map_smul' a M := by simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc,smul_sum]

def isolate (K : Type*) [Field K] [Algebra K R] (U : F → R) (b : F) : R →ₗ[K] R :=
  (LinearMap.mulLeft K (U 1 - 1)).comp (average K U b)

variable (K) {U : F → R} {b c : F} {M : R}

theorem average_eq (add : ∀ x y, U (x+y) = U x * U y)
    (act : ∀ x, M * U x = U (c*x) * M) :
    average K U b M = ∑ x, U ((c-b)*x) * M := by
  apply sum_congr rfl
  intro x _
  rw [mul_assoc,act,← mul_assoc,← add,sub_mul,neg_mul,sub_eq_neg_add]

theorem off (add : ∀ x y, U (x+y) = U x * U y)
    (act : ∀ x, M * U x = U (c*x) * M) (h : b ≠ c) : isolate K U b M = 0 := by
  change (U 1 - 1) * average K U b M = 0
  rw [average_eq K add act,sub_mul,one_mul,sub_eq_zero]
  have h' : ∑ x, U ((c-b)*x) * M = ∑ x, U x * M :=
    Fintype.sum_equiv (Equiv.mulLeft₀ _ (sub_ne_zero.mpr h.symm)) _ _ (fun _ => rfl)
  rw [h',mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft 1) _ _ fun x => by
    change U 1 * (U x * M) = U (1+x) * M
    rw [add,mul_assoc]

theorem diag (zero : U 0 = 1) (add : ∀ x y, U (x+y) = U x * U y)
    (act : ∀ x, M * U x = U (c*x) * M)
    (nontrivial : U 1 * M ≠ M) (hp : (Fintype.card F : K) ≠ 0) :
    isolate K U c M ≠ 0 := by
  change (U 1 - 1) * average K U c M ≠ 0
  rw [average_eq K add act,sub_self]
  simp only [zero_mul,zero,one_mul,sum_const,card_univ,← Nat.cast_smul_eq_nsmul K]
  rw [mul_smul_comm,sub_mul,one_mul]
  exact smul_ne_zero hp (sub_ne_zero.mpr nontrivial)

theorem scalar_bound [Module.Finite K R] [Fintype I] (b : I → F) (hb : Function.Injective b)
    (a : I → R) (zero : U 0 = 1) (add : ∀ x y, U (x+y) = U x * U y)
    (act : ∀ i x, a i * U x = U (b i*x) * a i)
    (nontrivial : ∀ i, U 1 * a i ≠ a i) (hp : (Fintype.card F : K) ≠ 0) :
    Fintype.card I ≤ finrank K R :=
  (isolated (x := a) (fun i => isolate K U (b i))
    (fun i => diag K zero add (act i) (nontrivial i) hp)
    (fun _ j ne => off K add (act j) (hb.ne ne))).fintype_card_le_finrank

end GIE.Slots
