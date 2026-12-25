module

public import GITheory.Auxiliary.SingleExponential.Central.Coupling
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The four remaining equations at each label

After splitting and reading the two permutations, the only constraints
are the internal transport, two terminal tests and a single insertion.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Slices
open scoped Kronecker

variable {G X I : Type} [Group G] [Fintype X] [DecidableEq X] {π : G →* Perm X}
    {F P D T : Type} [Field F] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

namespace Coupling

variable {R : Marking π I} (C : Coupling R F D T)

def Commutes (L : Matrix (D × T) (D × T) F)
    (V : Matrix (Fiber P D T) (Fiber P D T) F) [DecidableEq P] [Fintype P] : Prop :=
  (1 : Matrix (P × T) (P × T) F) ⊗ₖ L * V = V * (1 : Matrix (P × T) (P × T) F) ⊗ₖ L

variable [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
variable (g : G) (A : I → Matrix (P × D) (P × D) F)
    (B : R.Z → Matrix (Fiber P D T) (Fiber P D T) F)

abbrev turn (R : Marking π I) (g : G) (i : I) := R.T.shift.actEquiv (R.c i g)

theorem internal_test :
    C.op P (.inl 2) * assemble R g A B = assemble R g A B * C.op P (.inl 2) ↔
      ∀ i, R.T.Follows C.m (R.c i g) (fun j => B (i,j)) := by
  rw [op,assemble,parallel]
  simp only [Matrix.zero_mul,Matrix.mul_zero,true_and]
  exact within (R.ρ.actEquiv g) (turn R g) _ (fun _ _ => rfl) _ _

omit [DecidableEq D] in
theorem terminal_test (L : Matrix (D × T) (D × T) F) :
    let Z := Slices.join (0 : Matrix (Main I P D) (Main I P D) F)
      (target I R.T.finish ((1 : Matrix (P × T) (P × T) F) ⊗ₖ L))
    Z * assemble R g A B = assemble R g A B * Z ↔
      ∀ i, Commutes L (B (i,R.T.finish)) := by
  dsimp only
  rw [assemble,parallel]
  simp only [Matrix.zero_mul,Matrix.mul_zero,true_and]
  exact ending (R.ρ.actEquiv g) (turn R g) _ (fun _ _ => rfl) _ R.T.finish
    (fun i => R.T.shift_finish (R.c i g)) _

theorem arrow_test :
    C.op P (.inl 5) * assemble R g A B = assemble R g A B * C.op P (.inl 5) ↔
      ∀ i, Insertion.copy F P D T * B (i,R.T.start) = A i * Insertion.copy F P D T := by
  rw [op,assemble,vertical]
  exact link (R.ρ.actEquiv g) (turn R g) _ (fun _ _ => rfl) _ R.T.start
    (fun i => R.T.shift_start (R.c i g)) _ _

theorem checks : C.Works g (assemble R g A B) ↔ ∀ i,
    R.T.Follows C.m (R.c i g) (fun j => B (i,j)) ∧
    Commutes (Terminal.gate C.e) (B (i,R.T.finish)) ∧
    Commutes (Terminal.rotate C.e) (B (i,R.T.finish)) ∧
    Insertion.copy F P D T * B (i,R.T.start) = A i * Insertion.copy F P D T := by
  simp only [forall_and]
  have ht := terminal_test (R := R) g A B
  dsimp only at ht
  rw [← C.internal_test,← ht,← ht,← C.arrow_test]
  constructor
  · exact fun h => ⟨h (.inl 2),h (.inl 3),h (.inl 4),h (.inl 5)⟩
  rintro ⟨h₂,h₃,h₄,h₅⟩ (i|l)
  · fin_cases i
    · change 1 * _ = _ * 1
      rw [Matrix.one_mul,Matrix.mul_one]
    · exact (Slices.project _).mpr ⟨_,_,rfl⟩
    · exact h₂
    · exact h₃
    · exact h₄
    exact h₅
  exact (painted g _ _).mpr ⟨⟨A,rfl⟩,⟨B,rfl⟩⟩ l

end Coupling
end GI.Auxiliary.SingleExponential.Central
