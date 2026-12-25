module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMulti

@[expose] public section

/-! # Read native tensor units from slotwise lifts of the two digit vectors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

variable {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {W : ∀ i, X i → Type} [∀ i x, AddCommGroup (W i x)] [∀ i x, Module (K i) (W i x)]
    {w : ∀ i, X i → ℕ} (B : ∀ i x, Basis (Fin (w i x)) (K i) (W i x))
    {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] x, W i x))
    {l : ∀ i, List (X i)} (hl : ∀ i, Listing (l i))

open GI.Vector.Coordinates.Decompose

def Pairs (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ r : ∀ i x, Fin (w (u i) x), Digits (fun i => hl (u i)) Δ r →
    ∀ s : ∀ i x, Fin (w (u i) x), Digits (fun i => hl (u i)) Δ s →
      Coefficients (fun i => d (u i)) Δ (fun i => b (u i))
        (fun i => PiTensorProduct.map (fun x => Units.matrix (B (u i) x) (r i x) (s i x)))

variable [∀ i x, NeZero (w i x)]

set_option maxHeartbeats 500000 in
theorem unitsFromPairs (hm : Num Γ m) (hs : Num Γ (fun i => (l i).length))
    (hw : Radix.Entries (Γ := Γ) w l) (a : Pairs B d hl Γ b) :
    UnitEntries (physicalBasis B hl) d Γ b := by
  intro β Δ u inc r hr s ht
  have widths : Radix.Entries (Γ := Δ) (fun i => w (u i)) (fun i => l (u i)) := by
    intro γ Θ f j
    exact hw (u ∘ f) ⟨j.port ∘ inc.port,fun i z =>
      (j.value (inc.port i) z).trans (inc.value i (f z))⟩
  have h := columnDigits (fun i => B (u i)) (fun i => d (u i)) (fun i => hl (u i))
    (hm.weaken inc) (hs.weaken inc) widths
  have he := funext fun i : β => localUnits (B (u i)) (columnIndex (w := w) hl (u i)) (r i) (s i)
  apply Eq.mpr (congrArg (Coefficients (fun i => d (u i)) Δ (fun i => b (u i))) he)
  intro γ Θ v j
  exact a inc (fun i => (columnIndex (w := w) hl (u i)).symm (r i)) (h r hr)
      (fun i => (columnIndex (w := w) hl (u i)).symm (s i)) (h s ht) j

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
