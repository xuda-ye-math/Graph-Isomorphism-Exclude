module

public import GIReduce.Position.Batches.PrimeCorrection

@[expose] public section

/-! # The one-dimensional scalar expansion leaves the original prime solver unchanged -/

noncomputable section
set_option autoImplicit false
namespace GI.Position.Batches.Context

open GI.FiniteAlgebra Module MulOpposite

variable {p n m : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

namespace PrimeSpan

abbrev oneBasis (p : ℕ) [Fact p.Prime] := Basis.singleton (Fin 1) (ZMod p)

theorem basis_one (b : Basis (Fin n) (ZMod p) V) :
    (⟨n*1,basis (oneBasis p) b⟩ : Σ j, Basis (Fin j) (ZMod p) V) = ⟨n,b⟩ := by
  apply Sigma.ext (Nat.mul_one n)
  have bridge : ∀ (m : ℕ) (a : Basis (Fin m) (ZMod p) V) (h : m = n),
      (∀ i : Fin n, a (Fin.cast h.symm i) = b i) → HEq a b := by
    intro m a h
    subst m
    intro e
    apply heq_of_eq
    ext i
    exact e i
  apply bridge _ _ (Nat.mul_one n)
  intro i
  simp only [basis,Basis.reindex_apply,Basis.smulTower'_apply,oneBasis,
    Basis.singleton_apply,one_smul]
  apply congrArg b
  apply Fin.ext
  change i.val / 1 = i.val
  exact Nat.div_one _

theorem expand_one (xs : List V) : expand (oneBasis p) xs = xs := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    unfold expand Transport.expandRows at *
    rw [List.flatMap_cons,ih]
    simp [Coordinates.fromBasis,oneBasis,List.finRange_succ]

end PrimeSpan

variable {H C : Type*} [Group H] [Ring C] [Algebra (ZMod p) C]
    [Module Cᵐᵒᵖ V] [IsScalarTower (ZMod p) Cᵐᵒᵖ V]
    (D : Context (ZMod p) H V C) (a : Basis (Fin m) (ZMod p) C)
    (b : Basis (Fin n) (ZMod p) V) (rs ts : List V) (g : H)

open PrimeSpan

set_option maxHeartbeats 1000000 in
theorem primeRaw_one : D.primeRaw (oneBasis p) a b rs ts g =
    D.rawCorrection (oneBasis p) a b rs ts g := by
  change run (oneBasis p) a b (D.movedRows rs g) ts = _
  unfold run
  rw [expand_one,expand_one]
  have eq := congrArg₂ (fun (A : Σ j, Basis (Fin j) (ZMod p) C)
      (B : Σ j, Basis (Fin j) (ZMod p) V) =>
    TwoCopies.unitTest (A.2.map (opLinearEquiv (ZMod p))) (coeffAction (ZMod p) C V)
      (Coordinates.fromBasis B.2) (D.movedRows rs g) ts (oneBasis p))
    (basis_one a) (basis_one b)
  exact eq

theorem primeCorrection_one : D.primeCorrection (oneBasis p) a b rs ts g =
    D.correction (oneBasis p) a b rs ts g := by
  unfold primeCorrection correction
  simp only [primeRaw_one]

end GI.Position.Batches.Context
