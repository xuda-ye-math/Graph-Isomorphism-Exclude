module

public import Isomorphism.LogSquared.FrameRAM.ScheduleScan

@[expose] public section

/-! # Compute the shape test and the complete list of pair representatives -/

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

open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue Multiplicity.via Multiplicity.tower
variable [∀ i, Finite (A i)] {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    [∀ i, Finite (G i)] {b : α → ℕ} {z : ∀ i, Record (M i) (N i) (b i)}
    {v : ∀ i, Stacks.Host (G i)}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

omit [∀ i, Finite (G i)] in
theorem Record.index_read (i : α) (r : Fin ((z i).d.stage (z i).H).n) :
    r.val = ((z i).unplace r).val := by
  dsimp +instances only [Data.stage, Record.unplace, presentation, FieldAction.install] at r ⊢

namespace ScanData
variable (h : ScanData Γ z v)
include h

theorem rowList (r t : ∀ i, Fin ((z i).d.stage (z i).H).n)
    (hr : Num Γ (fun i => (r i).val)) (ht : Num Γ (fun i => (t i).val)) :
    PermList Γ (fun i => ((z i).row (r i) (t i)).map (fun g => (v i).act ((z i).read g))) := by
  have a := h.list (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    (fun i => (z i).unplace (r i)) (fun i => (z i).unplace (t i)) hr ht
  apply Word.congr a
  intro i
  apply congrArg (Codec.permutation (v i).degree).list.put
  exact (congrArg (List.map (v i).act) ((z i).row_eq (r i) (t i)).symm).trans List.map_map

theorem pairTest (r t : ∀ i, Fin ((z i).d.stage (z i).H).n)
    (hr : Num Γ (fun i => (r i).val)) (ht : Num Γ (fun i => (t i).val)) :
    Num Γ (fun i => bit (((z i).d.profile ((z i).d.stage (z i).H)).run (r i) (t i) = true)) :=
  by
    have a := h.access.band.pairTest (fun i => (z i).H) h.access.algebra
      (j := fun i => (z i).unplace (r i)) (hr.congr fun i => Record.index_read (z := z) i (r i)) h.access.source h.access.target
      (l := fun i => (z i).unplace (t i)) (ht.congr fun i => Record.index_read (z := z) i (t i))
    dsimp +instances only [Data.stage, Record.unplace, slot, presentation, FieldAction.install] at a ⊢
    exact a

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
