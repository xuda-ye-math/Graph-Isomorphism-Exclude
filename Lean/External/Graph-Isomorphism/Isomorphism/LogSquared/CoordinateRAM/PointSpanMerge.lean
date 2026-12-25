module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanStream

@[expose] public section

/-! # Merge and compress the stream on a faithful action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.FiniteAlgebra.Transport GI.RAM.Auxiliary.SingleExponential
open GI.Position.BudgetTest
namespace SpanJoin
variable {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (f : ∀ i, H i →* G i) (t : ∀ i, List (G i))
    (ans : ∀ i, G i → Option (GeneratorCoset (H i)))

theorem combine (faithful : ∀ i, Function.Injective (u i)) (hn : Num Γ n)
    (ht : PermList Γ (fun i => (t i).map (u i))) (hr : Reads u f t ans Γ)
    (s : ∀ i, List (G i)) (top : ∀ i, listGroup (s i) = ⊤)
    (test : ∀ i, List (G i) → G i → Bool) (ok : ∀ i, MembershipSpec (test i)) :
    Word Γ (fun i => Solvable.reply (u i)
      (shorten (test i) (GeneratorCoset.merge (responses f t ans i)))) := by
  apply ScanRAM.shorten u faithful hn test ok
  apply (Listed.Merge.raw_word hn (stream u f t ans hn ht hr)).congr
  intro i
  let R : Numbered (n i) (n i) (G i) :=
    ⟨u i,faithful i,s i,top i,GammaHat.of_injective (u i) (faithful i) (GammaHat.perm (by simp))⟩
  have h := Listed.Merge.raw_eq R (responses f t ans i)
  rw [Listed.Merge.stream_eq] at h
  exact h

end SpanJoin

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
