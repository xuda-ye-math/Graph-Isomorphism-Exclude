module

public import Isomorphism.LogSquared.CoordinateRAM.FourWays

@[expose] public section

/-! # Combine both dimensions and all indexed entries under the same family test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

variable {t : ∀ i, List (Dual (K i) (V i))}

theorem formCases {w : α → Bits} (hw : Word Γ w)
    (h : ∀ (d l : Bool) {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      (∀ i, firstBit (w (e i)) = d) → (∀ i, nextBit (w (e i)) = l) →
      FormList Δ (fun i => c (e i)) (fun i => b (e i)) (fun i => t (e i))) :
    FormList Γ c b t := by
  constructor
  · apply fourWays hw
    intro d l β e hd hl
    exact (h d l (Δ := Γ.reindex e) e ⟨id,fun _ _ => rfl⟩ hd hl).count
  · intro β Δ e u r s hr hs
    apply fourWays (Word.weaken hw u)
    intro d l γ g hd hl
    have inc : Inclusion Δ (Δ.reindex g) g := ⟨id,fun _ _ => rfl⟩
    have v := h d l _ (chain u inc) hd hl
    exact v.grid (Δ := Δ.reindex g) id ⟨id,fun _ _ => rfl⟩
      (fun z => r (g z)) (fun z => s (g z)) (hr.weaken inc) (hs.weaken inc)

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
