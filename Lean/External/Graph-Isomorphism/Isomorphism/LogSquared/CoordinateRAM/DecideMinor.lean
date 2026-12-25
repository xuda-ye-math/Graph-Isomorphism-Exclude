module

public import Isomorphism.LogSquared.CoordinateRAM.LocalForm

@[expose] public section

/-! # Evaluate a specified proposition by a two-column minor -/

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

variable {f g : ∀ i, Dual (K i) (V i)}
variable (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
    (ha : Read (Γ.bindFin n) (fun z => c z.1) (fun z => b z.1) (fun z => a z.1))
include hc hn ha

theorem decideMinor (hf : Entries Γ c b f) (hg : Entries Γ c b g)
    (r s : ∀ i, Fin (n i)) (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val))
    (q : α → Prop) (eq : ∀ i, (f i (b i (r i)) * g i (a i (b i (s i))) =
      f i (b i (s i)) * g i (a i (b i (r i)))) ↔ q i) :
    Num Γ (fun i => First.Image.bit (q i)) :=
  (compare (a := a) hc hn ha hf hg r s hr hs).congr fun i =>
    congrArg First.Image.bit (propext (eq i))

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
