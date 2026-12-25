module

public import GIMachine.Quartic.Affine.Height.Rates.Interface
public import GIMachine.Quartic.Affine.Recognize.Arithmetic
public import GIMachine.Quartic.Affine.Norm.Find

@[expose] public section

/-!
# A total factorial screen

The first possible natural degree is read in unary. Zero is reserved
for the unsuccessful branch. The factorial and group order on which the
test depends are compared in binary, even when no candidate exists.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Height.Compute GI.RAM.Quartic
open GI.RAM.First.Affine.Chart.Locate.Branch (factorial_word)

variable {α : Type} {Γ : Context α} {m k : α → ℕ}

theorem degree_none (m k : ℕ) :
    (Detect.degree? m k).getD 0 = 0 ↔ Detect.degree? m k = none := by
  cases h : Detect.degree? m k with
  | none => simp
  | some j =>
    have pos := (Detect.degree_spec h).1
    simp [show j ≠ 0 by omega]

theorem degree (hm : Word Γ (fun a => Binary.code (m a))) (hk : Num Γ k) :
    Num Γ (fun a => (Detect.degree? (m a) (k a)).getD 0) := by
  let n := fun a => k a + 1
  have i := Num.finIndex Γ n
  have f := factorial_word i
  have x := (Binary.double hm).liftFin n
  have eq := bit_and (Binary.le x f) (Binary.le f x)
  have lo := Binary.le (Binary.ofNum (Num.const (Γ.bindFin n) 5)) (Binary.ofNum i)
  let q := fun a (j : ℕ) => decide (5 ≤ j ∧ 2 * m a = j.factorial)
  apply Norm.searchRange q (hk.add (Num.const Γ 1))
  apply (bit_and lo eq).congr
  intro z
  simp only [q,decide_eq_true_eq,← le_antisymm_iff]

end GI.RAM.First.Quartic.Inflation.Affine.Height
