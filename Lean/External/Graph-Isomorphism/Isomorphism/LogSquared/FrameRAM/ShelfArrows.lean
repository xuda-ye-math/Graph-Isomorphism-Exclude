module

public import Isomorphism.LogSquared.FrameRAM.ShelfMotion

@[expose] public section

/-! # Compare the center arrows of two arbitrary quotient entries -/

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

variable (g : ∀ i, G i ⧸ N i) (r : ∀ i, Fin ((z i).d.stage (z i).H).n)
    (hg : Scan.Table Γ (fun i => (v i).act ((z i).read (g i))))
    (hr : Num Γ (fun i => (r i).val))
include hg

include hr in
theorem compare (k : ∀ i, G i ⧸ N i) (t : ∀ i, Fin ((z i).d.stage (z i).H).n)
    (hk : Scan.Table Γ (fun i => (v i).act ((z i).read (k i))))
    (a : ∀ i, ((z i).d.stage (z i).H).D.W.act (r i) (g i) = t i)
    (b' : ∀ i, ((z i).d.stage (z i).H).D.W.act (r i) (k i) = t i) :
    Num Γ (fun i => bit
      (readArrow ((z i).d.stage (z i).H).D (r i) (t i) (g i) =
        readArrow ((z i).d.stage (z i).H).D (r i) (t i) (k i))) := by
  have c : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  let x := fun i => (z i).read (g i)
  let y := fun i => (z i).read (k i)
  have m := Reduction.equalAtBit h.access.algebra (j := fun i => (z i).unplace (r i))
    (hr.congr fun i => Record.index_read (z := z) i (r i))
    (fun i => (z i).H) x (h.access.twist c x hg)
    (h.across g hg) (k := fun i => (z i).unplace (t i))
    (fun i => ((z i).liftedAction (g i) (r i)).trans (congrArg (z i).unplace (a i)))
    y (h.access.twist c y hk) (h.across k hk)
    (fun i => ((z i).liftedAction (k i) (r i)).trans (congrArg (z i).unplace (b' i)))
  exact m.congr fun i => congrArg bit ((z i).liftedArrow (g i) (k i) (r i) (t i))

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
