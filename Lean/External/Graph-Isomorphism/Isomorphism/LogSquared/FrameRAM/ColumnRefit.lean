module

public import Isomorphism.LogSquared.FrameRAM.ColumnSite

@[expose] public section

/-! # Install the computed comparison at the same key of the quotient schedule -/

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
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M) {N : Subgroup G} [N.Normal]
    (P : Motion.Presentation p M.action.twist N)
local notation "R" => Multiplicity.realizeOn M P d.basis
local notation "X" => piece M M.left
local notation "Y" => piece M M.right

variable [∀ i j, DecidableEq (Iso P.D i j)]
    (s : List (G ⧸ N)) (l : List (Fin P.n)) (τ : G ⧸ N → G)
    (hτ : Function.RightInverse τ (QuotientGroup.mk' N))
    (q : Key P.D s (d.profile P) l)

def refit :
    Site P.D s (d.profile P) l (QuotientGroup.mk' N) τ (bandAction M).spaces
      ((R).parts X) ((R).parts Y) q where
  problem := d.scheduled P s l τ hτ q
  encode := (R).encode q.val.1
  injective := (R).encode_inj q.val.1
  moved := (R).encoded_move X (destination M (τ q.val.2.2)) q.val.1
    (d.scheduled_rank P s l τ hτ q)
  target := by
    have hm := ((calls_iff P.D s (d.profile P) l q.val.1 q.val.2.1 q.val.2.2).mp q.property).2.2.2
    have ht := rep_hits P.D q.val.1 q.val.2.1 s q.val.2.2 hm
    have h : P.D.W.act q.val.2.1 (QuotientGroup.mk' N (τ q.val.2.2)⁻¹) = q.val.1 := by
      rw [map_inv,hτ]
      exact (P.D.W.act_eq_iff _ _ _).mp ht
    exact (R).encoded_target X Y q.val.1 h (d.scheduled_rank P s l τ hτ q)

end Data
end Bands

end GI.LogSquared.FrameRAM
end
