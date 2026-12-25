module

public import Isomorphism.LogSquared.FrameRAM.DifferenceRank

@[expose] public section

/-! # Recover a scalar preimage in the cyclic quotient -/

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


abbrev Low (M : Layer A (ZMod p) G) := M.W ⧸ M.band

abbrev coefficient (x : M.W) : A →ₗ[ZMod p] Low M :=
  toLow.comp (evaluate (M := M) x)

def choose (x : M.W) (u : Low M) : A :=
  ((axes d.algebra).solve (axes d.low) (coefficient (M := M) x) u).getD 0

theorem choose_eq (x : M.W) (u : Low M) {X : Submodule A M.W}
    (hx : X ⊔ M.band = ⊤) (he : X = Submodule.span A {x}) :
    d.choose x u • M.band.mkQ x = u := by
  have e : ∃ a, coefficient (M := M) x a = u := by
    obtain ⟨a,ha⟩ := generator hx he u
    exact ⟨a, (map_smul M.band.mkQ a x).trans ha⟩
  exact (map_smul M.band.mkQ _ x).symm.trans
    ((axes d.algebra).solve_getD (axes d.low) _ u e)

abbrev pre (g : G) :=
  d.choose M.point (M.band.mkQ ((M.action.act g).symm M.point))

theorem pre_eq (g : G) :
    M.action.down M.stable g (d.pre g • originPoint) = originPoint (M := M) := by
  rw [pre,originPoint,d.choose_eq _ _ M.aligned M.cyclic,M.action.down_mk,
    LinearEquiv.apply_symm_apply]

end Data
end Bands

end GI.LogSquared.FrameRAM
end
