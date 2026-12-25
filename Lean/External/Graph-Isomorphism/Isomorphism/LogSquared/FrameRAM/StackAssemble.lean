module

public import Isomorphism.LogSquared.FrameRAM.StackWeaken
public import Isomorphism.LogSquared.FrameRAM.StackRoute

@[expose] public section

/-! # Assemble both endpoint frames of a recursive comparison from the band rows -/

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
    (s : ∀ i, Stacks.Route ((P i).localGroup (j i)))
    (src : Word Γ (fun i => (d i).sourceWord))
    (tgt : Word Γ (fun i => matrix (d i).basis ((d i).carried (g i))))
include h src tgt

theorem frames :
    Stacks.Call.Frames Γ (fun i => (d i).call (P i) (j i) (g i) (he i) (c i) (s i)) := by
  intro β Δ u inc r l hr hl
  have t := h.pull inc
  exact ⟨firstEntry (M := fun i => M (u i)) (P := fun i => P (u i)) (d := fun i => d (u i))
    t (fun i => g (u i)) (fun i => he (u i)) r l hr hl (src.weaken inc),
    lastEntry (M := fun i => M (u i)) (P := fun i => P (u i)) (d := fun i => d (u i))
      t (fun i => g (u i)) (fun i => he (u i)) r l hr hl (tgt.weaken inc)⟩

theorem stackedData (hd : Num Γ (fun i => (s i).degree))
    (seeds : PermList Γ (fun i => (s i).seeds.entries.map (s i).act))
    (motion : Stacks.Call.Movements Γ
      (fun i => (d i).call (P i) (j i) (g i) (he i) (c i) (s i))) :
    Node.Data Γ (fun i => ((d i).call (P i) (j i) (g i) (he i) (c i) (s i)).node) := by
  apply Stacks.Call.View.data
  exact ⟨h.field,h.copies,Multiplicity.rank (M := M) (P := P) h
    (fun i => piece (M i) (M i).left) (fun i => (d i).firstRows)
    (fun i => (d i).first_span) src,hd,seeds,
    frames (M := M) (P := P) (d := d) h g he s src tgt,motion⟩

end Bands

end GI.LogSquared.FrameRAM
end
