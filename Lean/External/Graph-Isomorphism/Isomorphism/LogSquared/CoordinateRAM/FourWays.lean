module

public import Isomorphism.LogSquared.CoordinateRAM.PairedGet
public import Isomorphism.First.Quartic.Projection.Listed.Parts
public import Isomorphism.LogSquared.CoordinateRAM.DoubleIndex

@[expose] public section

/-! # Dispatch a formula by the two visible family bits -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.RAM.QuarticProjection.Listed.Parts

def firstBit (w : Bits) := w.headD false
def nextBit (w : Bits) := (w.drop 1).headD false

theorem fourWays {w z : α → Bits} (hw : Word Γ w)
    (h : ∀ (a b : Bool) {β : Type} (e : β → α), (∀ i, firstBit (w (e i)) = a) →
      (∀ i, nextBit (w (e i)) = b) → Word (Γ.reindex e) (fun i => z (e i))) :
    Word Γ z := by
  have hs := hw.drop (Num.const Γ 1)
  apply top hw
  · intro β e he
    apply top (Word.reindex hs e)
    · exact fun f hf => h true true (e ∘ f) (fun i => he (f i)) hf
    · exact fun f hf => h true false (e ∘ f) (fun i => he (f i)) hf
  · intro β e he
    apply top (Word.reindex hs e)
    · exact fun f hf => h false true (e ∘ f) (fun i => he (f i)) hf
    · exact fun f hf => h false false (e ∘ f) (fun i => he (f i)) hf

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
