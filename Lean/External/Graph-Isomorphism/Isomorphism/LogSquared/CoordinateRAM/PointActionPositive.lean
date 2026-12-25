module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionContract

@[expose] public section

/-! # Execute a positive rank chart from its widths, images, source map and local entries -/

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

variable {H : α → Type} [∀ i, Group (H i)]
    (M : ∀ i, TensorMotion (K i) (W i) (H i)) (g : ∀ i, H i)

variable [∀ i x, NeZero (w i x)]

abbrev physicalBasis := productBasis B (columnIndex (w := w) hl)

structure Chart (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop where
  widths : Radix.Entries (Γ := Γ) w l
  conversion : UnitEntries (physicalBasis B hl) d Γ b ∨
    Images (physicalBasis B hl) d Γ b ∨ Images d (physicalBasis B hl) Γ b
  sources : Sources hl M g Γ
  matrices : Local B hl M g Γ b

theorem evaluateChart (h : Nonunit.Visible Γ b) (hm : Num Γ m)
    (hs : Num Γ (fun i => (l i).length)) (c : Chart B d hl M g Γ b)
    (v : ∀ i, ⨂[K i] j, W i j)
    (hv : Word Γ (fun i => JobTape.restrictedRow (b i) (d i) (v i))) :
    Word Γ (fun i => JobTape.restrictedRow (b i) (d i) ((M i).operator (g i) (v i))) := by
  have f : Factors M B g (columnIndex (w := w) hl) Γ b l :=
    factors B d hl M g hm hs c.widths c.sources c.matrices
  have hn := countColumns B d hl hm
  rcases c.conversion with u | a
  · exact viaUnits M B g (columnIndex (w := w) hl) d h hn hm l hl hs u f v hv
  · exact viaImages M B g (columnIndex (w := w) hl) d h hn hm l hl hs a f v hv

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
