module

public import Isomorphism.LogSquared.FrameRAM.BandActions

@[expose] public section

/-! # Word interfaces for the two subspaces and subsequent generator motion -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M)

abbrev sourceWord := matrix d.basis (d.within M.left M.point M.cyclic)
abbrev targetWord := matrix d.basis (d.within M.right M.target M.cyclic')

end Data
end Bands

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands

open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

def Action (Γ : Formula.Context α) (d : ∀ i, Data (M i)) (g : ∀ i, G i) : Prop :=
  ∀ v : ∀ i, Motion.band (M i), Word Γ (fun i => vector (d i).basis (v i)) →
    Word Γ (fun i => vector (d i).basis ((Motion.bandAction (M i)).act (g i) (v i)))

theorem Visible.action (h : Visible Γ d) (g : ∀ i, G i)
    (act : ∀ x : ∀ i, (M i).W, Word Γ (fun i => vector (d i).base (x i)) →
      Word Γ (fun i => vector (d i).base ((M i).action.act (g i) (x i)))) :
    Action Γ d g :=
  h.move g act

end Bands

end GI.LogSquared.FrameRAM
end
