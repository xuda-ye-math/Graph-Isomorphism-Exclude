module

public import Isomorphism.LogSquared.FrameRAM.ColumnCarry
public import Isomorphism.LogSquared.FrameRAM.ColumnShape

@[expose] public section

/-! # All five numerical tests from the band, two row lists and a factor index -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}
attribute [local instance] Multiplicity.via Multiplicity.tower
variable {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    {P : ∀ i, Motion.Presentation (p i) (M i).action.twist (N i)}
    {j : ∀ i, Fin (P i).n} {k : α → ℕ}
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) ((P i).D.K (j i))}
    (h : Multiplicity.Cells Γ (Z := fun i => Motion.band (M i))
      (fun i => (P i).D.K) (fun i => (P i).d) (fun i => (d i).basis) j c)
    (hl : Word Γ (fun i => (d i).sourceWord))
    (hr : Word Γ (fun i => (d i).targetWord))

include h hl hr in
theorem sizes : Sizes Γ (fun i => (d i).profile (P i)) j := by
  refine ⟨h.visible.copies,h.width,?_,?_,?_⟩
  · apply h.field.size.congr
    intro i
    change k i = finrank (ZMod (p i)) ((P i).D.K (j i))
    rw [finrank_eq_card_basis (c i),Fintype.card_fin]
  · exact Multiplicity.rank (M := M) (P := P) h (fun i => piece (M i) (M i).left)
      (fun i => (d i).firstRows) (fun i => (d i).first_span) hl
  · exact Multiplicity.rank (M := M) (P := P) h (fun i => piece (M i) (M i).right)
      (fun i => (d i).lastRows) (fun i => (d i).last_span) hr

end Bands

end GI.LogSquared.FrameRAM
end
