module

public import GIMachine.Quartic.Affine.Recognize.Arithmetic
public import GIMachine.Quartic.Binary.Division

@[expose] public section

/-! # Test the width cost in binary before allocating any subset labels -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Affine.Chart.Locate.Branch (factorial_word)
variable {n k b : α → ℕ}

theorem binomial (hn : Num Γ n) (hk : Num Γ k) (hle : ∀ i, k i ≤ n i) :
    Word Γ (fun i => Binary.code ((n i).choose (k i))) := by
  apply (Binary.div (factorial_word hn)
    (Binary.mul (factorial_word hk) (factorial_word (hn.sub hk)))).congr
  intro i
  rw [Nat.choose_eq_factorial_div_factorial (hle i)]

theorem widthPrice (hn : Num Γ n) (hk : Num Γ k) (hb : Num Γ b)
    (hle : ∀ i, k i ≤ n i) :
    Num Γ (fun i => bit (2 ^ k i * (n i).choose (k i) ≤ b i)) :=
  Binary.le (Binary.shift hk (binomial hn hk hle)) (Binary.ofNum hb)

theorem boundedBinary {x : α → ℕ} (hx : Word Γ (fun i => Binary.code (x i)))
    (hb : Num Γ b) (hle : ∀ i, x i ≤ b i) : Num Γ x := by
  let m := fun i => b i + 1
  let j : ∀ i, Fin (m i) := fun i => ⟨x i,Nat.lt_succ_of_le (hle i)⟩
  exact firstFin (p := fun i a => x i ≤ a.val) (hb.add (Num.const Γ 1))
    (Binary.le (hx.liftFin m) (Binary.ofNum (Num.finIndex Γ m))) j
    (fun _ => le_rfl) (fun _ _ h => h.not_ge)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
