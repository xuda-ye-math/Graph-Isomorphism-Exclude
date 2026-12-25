module

public import Isomorphism.LogSquared.CoordinateRAM.Quantify

@[expose] public section

/-! # Quantify over the two line indices and the two test vectors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.LabelScheme

def chain {β γ : Type} {Δ : Formula.Context β} {Ω : Formula.Context γ}
    {e : β → α} {f : γ → β} (u : Inclusion Γ Δ e) (v : Inclusion Δ Ω f) :
    Inclusion Γ Ω (fun z => e (f z)) :=
  ⟨fun i => v.port (u.port i),fun i z => (v.value _ z).trans (u.value i (f z))⟩

variable {k : α → ℕ} {q : ∀ i, Fin (k i) → Fin (k i) → Prop}

def PairTest (Γ : Formula.Context α) (q : ∀ i, Fin (k i) → Fin (k i) → Prop) :=
  ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ i j : ∀ z, Fin (k (e z)), Num Δ (fun z => (i z).val) → Num Δ (fun z => (j z).val) →
      Num Δ (fun z => bit (q (e z) (i z) (j z)))

theorem everyPair (hk : Num Γ k) (h : PairTest Γ q) :
    Num Γ (fun z => bit (∀ i j, q z i j)) := by
  apply everyDigit (q := fun z i => ∀ j, q z i j) hk
  intro β Δ e u i hi
  apply everyDigit (q := fun z j => q (e z) (i z) j) (hk.weaken u)
  intro γ Ω f v j hj
  exact h _ (chain u v) (fun z => i (f z)) j (hi.weaken v) hj

theorem findPair {m n : α → ℕ} (hk : Num Γ k) (hm : Num Γ m) (hn : Num Γ n)
    (h : PairTest Γ q) :
    Num Γ (fun z => bit (∃ i j, i.val = m z ∧ j.val = n z ∧ q z i j)) := by
  apply someDigit (q := fun z i => ∃ j, i.val = m z ∧ j.val = n z ∧ q z i j) hk
  intro β Δ e u i hi
  apply someDigit (q := fun z j => (i z).val = m (e z) ∧ j.val = n (e z) ∧ q (e z) (i z) j)
    (hk.weaken u)
  intro γ Ω f v j hj
  exact bit_and (bit_eq_num (hi.weaken v) (hm.weaken (chain u v)))
    (bit_and (bit_eq_num hj (hn.weaken (chain u v)))
      (h _ (chain u v) (fun z => i (f z)) j (hi.weaken v) hj))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
