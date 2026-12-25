module

public import GITheory.LogSquared.Models.Ambient

@[expose] public section

/-!
# Constructing the three isometry tables with explicit membership tests
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open _root_.CFSG.Open GI.Simple.ClassicalBridge GI.LogSquared.Classical.Twist.Data

variable [DecidableEq F] [Finite F]

def spTable (s : CoverTable F) (n : ℕ) : CoverTable (StatedSp n F) :=
  (ambient s (finSumFinEquiv (m := n) (n := n)).symm).close
    (fun g => decide (g.valᵀ * gram n F * g.val = gram n F))
    (fun g => g.valᵀ * gram n F * g.val = gram n F)
    (fun _ => by rw [decide_eq_true_eq])

def suTable (s : CoverTable F) (m q : ℕ) : CoverTable (StatedSU m q F) :=
  (ambient s (Equiv.refl (Fin m))).close
    (fun g => decide (g.val.det = 1 ∧ (g.val.map (· ^ q))ᵀ * g.val = 1))
    (fun g => g.val.det = 1 ∧ (g.val.map (· ^ q))ᵀ * g.val = 1)
    (fun _ => by rw [decide_eq_true_eq])

variable {m : ℕ}

def preserves (s : CoverTable F) (A : Matrix (Fin m) (Fin m) F) (g : GL (Fin m) F) : Bool :=
  (tuples s.rows m).all fun x => decide (value A (g.val *ᵥ x) = value A x)

omit [Finite F] in
theorem preserves_iff (s : CoverTable F) (A : Matrix (Fin m) (Fin m) F) (g : GL (Fin m) F) :
    preserves s A g = true ↔ ∀ x, quadratic A (g.val *ᵥ x) = quadratic A x := by
  simp only [preserves,List.all_eq_true,tuples_all s.all,forall_const,decide_eq_true_eq,
    quadratic_apply]
  rfl

omit [DecidableEq F] [Finite F] in
theorem omega_value (A : Matrix (Fin m) (Fin m) F) :
    matrixOmega (value A) = matrixOmega (quadratic A) :=
  congrArg matrixOmega (funext fun x => (quadratic_apply A x).symm)

def orthogonalTable (s : CoverTable F) (A : Matrix (Fin m) (Fin m) F) :
    CoverTable (matrixOmega (value A)) :=
  let w := ambient s (Equiv.refl (Fin m))
  let iso : CoverTable (matrixIsometries (value A)) :=
    w.close (preserves s A) (fun g => ∀ x, value A (g.val *ᵥ x) = value A x)
      (fun g => by simp only [preserves,List.all_eq_true,tuples_all s.all,forall_const,
        decide_eq_true_eq])
  w.derive iso

omit [DecidableEq F] in
theorem subgroup_size {I : Type} [Fintype I] [DecidableEq I]
    {H : Subgroup (GL I F)} (w : CoverTable H) :
    w.rows.length ≤ Nat.card F ^ (Nat.card I * Nat.card I) := by
  rw [w.length,← Matrix.card_matrix]
  exact Nat.card_le_card_of_injective (fun g : H => g.val.val)
    (Units.val_injective.comp Subtype.val_injective)

end GI.LogSquared.Models

