module

public import Isomorphism.LogSquared.Feedback.Standalone

@[expose] public section

/-! # Compiling an ordinary transformation to a polynomial bit program -/

set_option autoImplicit false
namespace GI.LogSquared.CoreRAM
open GI.RAM GI.RAM.First.Labels GI.LogSquared.Feedback

universe u
variable {ι : Type u}

def Polynomial (x y : ι → Bits) : Prop :=
  ∃ (p : Program) (b : ℕ), ∀ i, RunsIn p (x i) (y i) (((x i).length+2)^b)

private theorem flat (a b n : ℕ) :
    LogSquaredBudget a b n 0 = 2^a * (n+2)^b := by
  rw [LogSquaredBudget,show Nat.clog 2 (0+2) = 1 by decide,one_pow,Nat.mul_one]

theorem polynomial {x y : ι → Bits} (h : Transform x y) : Polynomial x y := by
  obtain ⟨P,A,b,run⟩ := h.program
  have block : Implements 5 (fun i => (x i).length) (fun _ => 0) x y := by
    refine ⟨P 5,A,b,?_⟩
    intro i s hs _
    apply (run 5 i s hs).mono
    rw [flat]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (Nat.le_succ _) _)
  obtain ⟨p,t,k,exec⟩ := standalone block (fun _ => le_rfl)
  refine ⟨p,t+k,?_⟩
  intro i
  obtain ⟨c,s,ev,out,fee⟩ := exec i
  rw [flat] at fee
  rw [pow_add]
  exact ⟨c,s,ev,out,fee.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))⟩

end GI.LogSquared.CoreRAM
