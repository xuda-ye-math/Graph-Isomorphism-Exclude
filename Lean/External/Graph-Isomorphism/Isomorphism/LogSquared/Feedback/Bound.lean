module

public import Isomorphism.LogSquared.Feedback.Run

@[expose] public section

/-!
# Uniform charges on a family of executions

All exponents in these bounds are chosen before the input. The index
may contain correctness data or a choice of valid replies.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

universe u
variable {ι : Type u} {N d f g : ι → ℕ}

def Paid (N d f : ι → ℕ) : Prop := ∃ a b, ∀ i, f i ≤ LogSquaredBudget a b (N i) (d i)

namespace Paid

theorem const (N d : ι → ℕ) (k : ℕ) : Paid N d (fun _ => k) :=
  ⟨0,k,fun i => LogSquaredBudget.constant k (N i) (d i)⟩

theorem input (N d : ι → ℕ) : Paid N d N := by
  refine ⟨0,1,fun i => ?_⟩
  rw [LogSquaredBudget.scale,pow_zero,pow_one,one_mul]
  omega

theorem scale (N d : ι → ℕ) : Paid N d (fun i => (Scales.mk (d i)).P) := by
  refine ⟨1,0,fun i => ?_⟩
  rw [LogSquaredBudget.scale,pow_one,pow_zero,mul_one]

theorem mono (hf : Paid N d f) (le : ∀ i, g i ≤ f i) : Paid N d g := by
  obtain ⟨a,b,h⟩ := hf
  exact ⟨a,b,fun i => (le i).trans (h i)⟩

theorem add (hf : Paid N d f) (hg : Paid N d g) : Paid N d (fun i => f i + g i) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,e,t⟩ := hg
  exact ⟨a+c,b+e+1,fun i => LogSquaredBudget.sum (h i) (t i)⟩

theorem mul (hf : Paid N d f) (hg : Paid N d g) : Paid N d (fun i => f i * g i) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,e,t⟩ := hg
  exact ⟨a+c,b+e,fun i => LogSquaredBudget.product (h i) (t i)⟩

theorem pow (hf : Paid N d f) (k : ℕ) : Paid N d (fun i => (f i)^k) := by
  obtain ⟨a,b,h⟩ := hf
  exact ⟨a*k,b*k,fun i => LogSquaredBudget.power (h i) k⟩

theorem change_size (hf : Paid N d f) (a b : ℕ) :
    Paid N d (fun i => LogSquaredBudget a b (f i) (d i)) := by
  simp only [LogSquaredBudget.scale]
  exact ((scale N d).pow a).mul ((hf.add (const N d 2)).pow b)

end Paid

end GI.LogSquared.Feedback
end
