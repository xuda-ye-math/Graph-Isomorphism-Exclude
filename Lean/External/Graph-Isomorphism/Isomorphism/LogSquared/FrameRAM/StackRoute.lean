module

public import Isomorphism.LogSquared.FrameRAM.StackData

@[expose] public section

/-! # Attach a faithful group route to the computed comparison of one source and target -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks

structure Route (G : Type) [Group G] where
  Y : Type
  [finite : Fintype Y]
  [eqY : DecidableEq Y]
  z : Limits
  panel : Panel z
  incl : G →* Full panel.T Y
  injective : Function.Injective incl
  degree : ℕ
  act : G →* Perm degree
  faithful : Function.Injective act
  seeds : Seeds G

attribute [instance] Route.finite Route.eqY
end Stacks

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M) {N : Subgroup G} [N.Normal]
    (P : Motion.Presentation p M.action.twist N) (j : Fin P.n)




variable (g : G) (he : (Multiplicity.realizeOn M P d.basis).rank j (destination M g) = (Multiplicity.realizeOn M P d.basis).rank j (piece M M.left))
    {k : ℕ} (c : Basis (Fin k) (ZMod p) (P.D.K j)) (s : Stacks.Route (P.localGroup j))

def call : Stacks.Call where
  p := p
  Y := s.Y
  z := s.z
  panel := s.panel
  K := P.D.K j
  e := k
  b := c
  G := P.localGroup j
  incl := s.incl
  injective := s.injective
  degree := s.degree
  act := s.act
  faithful := s.faithful
  seeds := s.seeds
  n := (Multiplicity.realizeOn M P d.basis).copies j
  width := P.d j
  r := (Multiplicity.realizeOn M P d.basis).rank j (piece M M.left)
  q := d.matchup P j g he

theorem call_dimension :
    (d.call P j g he c s).node.v.d = (d.profile P).child j := by
  rw [Stacks.Call.dimension,Shape.child]
  change (Multiplicity.realizeOn M P d.basis).copies j * (Multiplicity.realizeOn M P d.basis).rank j (piece M M.left) * k =
    (Multiplicity.realizeOn M P d.basis).copies j * (Multiplicity.realizeOn M P d.basis).rank j (piece M M.left) * finrank (ZMod p) (P.D.K j)
  rw [finrank_eq_card_basis c,Fintype.card_fin]

theorem call_solutions :
    (d.call P j g he c s).node.solutions = ((Multiplicity.realizeOn M P d.basis).comparison (piece M M.left) (destination M g) j he).request :=
  (d.call P j g he c s).solutions.trans (d.matchup_eq P j g he)

end Data
end Bands

end GI.LogSquared.FrameRAM
end
