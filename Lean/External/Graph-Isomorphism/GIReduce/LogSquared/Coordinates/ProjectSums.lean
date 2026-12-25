module

public import GIReduce.LogSquared.Coordinates.CenterTuple

@[expose] public section

/-! # Evaluate the rational projector by two ordinary finite sums -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Coordinates.Native.Readout
open Matrix Module Multiplicative
open scoped MatrixGroups

namespace Descent

variable {F K V : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
    {n m j t : ℕ}

open GI.LogSquared.Classical.Twist.Data GI.LogSquared.Models
variable {p : ℕ} [Fact p.Prime] [Fintype F] [Algebra (ZMod p) F]

variable (w : CoverTable F) (l : Dual (ZMod p) F) (τ : Full (m+1) F K V)

def constantTail (m : ℕ) (F : Type) [Field F] (j : ℕ) : Fin (m+2) → F :=
  fun _ => j • (1 : F)

def differences (p : ℕ) (τ : Full (m+1) F K V) (x : V) :=
  ∑ j : Fin p, (x - move τ (constantTail m F j.val) x)

omit [Fintype F] in
theorem constant_tail (j : Fin p) :
    toTail m (constantTail m F j.val) = primeIndex p j • (fun _ => (1 : F)) := by
  ext i
  exact (Nat.cast_smul_eq_nsmul (ZMod p) j.val (1 : F)).symm

omit [Fintype F] in
theorem differences_eq (x : V) :
    differences p τ x = p • x - avg (Pair.ofFull (ι := Unit ⊕ Ix m) τ).translation p
      (fun _ => (1 : F)) x := by
  rw [differences,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  apply congrArg (p • x - ·)
  apply Fintype.sum_equiv (primeIndex p)
  intro j
  unfold move
  rw [constant_tail]
  rfl

theorem project_sums (x : V) :
    project (Pair.ofFull (ι := Unit ⊕ Ix m) τ).translation
        (coordinate (ι := Ix m) l) (fun _ => 1) x =
      differences p τ (collected w l τ x) := by
  rw [project_apply,differences_eq,collected_eq]

end Descent

end GI.LogSquared.Coordinates.Native
end
