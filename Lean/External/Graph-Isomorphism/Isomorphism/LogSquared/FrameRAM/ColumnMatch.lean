module

public import Isomorphism.LogSquared.FrameRAM.ColumnScale

@[expose] public section

/-! # The ordered frame entries of the two actual cyclic generators -/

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

    (g : ∀ i, G i)
    (he : ∀ i, (Multiplicity.realizeOn (M i) (P i) (d i).basis).rank (j i)
      (Data.destination (M i) (g i)) = ((d i).profile (P i)).left (j i))
    (r : ∀ i, Fin (((d i).profile (P i)).left (j i)))
    (l : ∀ i, Fin (((d i).profile (P i)).copies (j i)))
    (hr : Num Γ (fun i => (r i).val)) (hl : Num Γ (fun i => (l i).val))
include h hr hl

theorem firstEntry (src : Word Γ (fun i => (d i).sourceWord)) :
    Word Γ (fun i => vector (c i) ((((d i).matchup (P i) (j i) (g i) (he i)).first (r i)).val (l i))) :=
  Multiplicity.frameEntry (M := M) (P := P) h (fun i => piece (M i) (M i).left)
    (fun i => (d i).firstRows) (fun i => (d i).first_span) src (fun _ => rfl) r hr l hl

theorem lastEntry (tgt : Word Γ (fun i => matrix (d i).basis ((d i).carried (g i)))) :
    Word Γ (fun i => vector (c i) ((((d i).matchup (P i) (j i) (g i) (he i)).last (r i)).val (l i))) :=
  Multiplicity.frameEntry (M := M) (P := P) h (fun i => Data.destination (M i) (g i))
    (fun i => (d i).carried (g i)) (fun i => (d i).carried_span (g i)) tgt he r hr l hl

end Bands

end GI.LogSquared.FrameRAM
end
