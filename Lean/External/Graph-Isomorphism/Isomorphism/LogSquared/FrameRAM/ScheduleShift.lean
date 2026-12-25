module

public import Isomorphism.LogSquared.FrameRAM.ScheduleReply
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # A successful local solution is shifted on the right and failure remains empty -/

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

namespace ScanData
variable (h : ScanData Γ z v)
include h

theorem outcome (q : ∀ i, (z i).Key) (hw : Word Γ (fun i => (z i).name (v i) (q i)))
    (u : Node.Solved Γ (fun i => ((z i).child (q i) (v i)).node)) :
    ∃ r : ∀ i, Stack.Reply ((z i).site (q i)).request,
      Word Γ (fun i => Solvable.reply (v i).act ((z i).send (q i) (r i))) := by
  obtain ⟨r,hr⟩ := Stacks.Call.solved (a := fun i => (z i).child (q i) (v i))
    u h.access.degree
  have a := Schedule.parts (v := fun i g => (v i).act ((z i).read g))
    (t := fun i => (q i).val) hw
  refine ⟨r,?_⟩
  exact sharedShift (fun i => (v i).act)
    (fun i => ((z i).d.locked (z i).H ((z i).source (q i))).subtype)
    (fun i => (z i).lift (q i)) (fun i => (r i).answer)
    h.access.degree a.2.2 hr

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
