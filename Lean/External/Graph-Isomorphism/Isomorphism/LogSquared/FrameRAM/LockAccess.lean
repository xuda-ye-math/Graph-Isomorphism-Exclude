module

public import Isomorphism.LogSquared.FrameRAM.LockJob

@[expose] public section

/-! # Assemble a recursive input from the selected key and its generators -/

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
    (h : Access Γ (fun i => (z i).d) v)
    (q : ∀ i, (z i).Key)

include h in
theorem Access.child (hr : Num Γ (fun i => ((z i).source (q i)).val))
    (hg : Scan.Table Γ (fun i => (v i).act ((z i).lift (q i))))
    (hs : PermList Γ (fun i =>
      ((z i).seeds ((z i).source (q i))).entries.map (fun g => (v i).act g.val))) :
    Node.Data Γ (fun i => ((z i).child (q i) (v i)).node) :=
  h.data (fun i => (z i).H) (j := fun i => (z i).source (q i)) hr
    (fun i => (z i).lift (q i)) (fun i => (z i).matchRank (q i))
    (fun i => (z i).seeds ((z i).source (q i))) hg hs

end Bands

end GI.LogSquared.FrameRAM
end
