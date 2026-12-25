module

public import Isomorphism.LogSquared.FrameRAM.ColumnProfile

@[expose] public section

/-! # Restore the comparison at a scheduled key with the full inverse-translated target -/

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

include hτ in
theorem scheduled_rank :
    (R).rank q.val.1 (destination M (τ q.val.2.2)) = (R).rank q.val.1 X := by
  obtain ⟨⟨i,j,t⟩,hq⟩ := q
  obtain ⟨_,_,hr,hm⟩ := (calls_iff P.D s (d.profile P) l i j t).mp hq
  have ht := rep_hits P.D i j s t hm
  have h : P.D.W.act j (QuotientGroup.mk' N (τ t)⁻¹) = i := by
    rw [map_inv,hτ]
    exact (P.D.W.act_eq_iff i j t).mp ht
  have he : (R).rank i X = (R).rank j Y := ((run_iff _ i j).mp hr).1.2.2.2
  exact ((R).rank_move h Y).symm.trans he.symm

def scheduled := d.matchup P q.val.1 (τ q.val.2.2) (d.scheduled_rank P s l τ hτ q)

theorem scheduled_eq :
    (d.scheduled P s l τ hτ q).request = ((R).site X Y s l τ hτ q).problem.request := by
  obtain ⟨⟨i,j,t⟩,hq⟩ := q
  exact d.matchup_eq P i (τ t) (d.scheduled_rank P s l τ hτ ⟨(i,j,t),hq⟩)

def reply (a : Stack.Reply (d.scheduled P s l τ hτ q).request) :
    Stack.Reply ((R).site X Y s l τ hτ q).problem.request :=
  ⟨a.answer,a.sound.trans (d.scheduled_eq P s l τ hτ q),a.short⟩

end Data
end Bands

end GI.LogSquared.FrameRAM
end
