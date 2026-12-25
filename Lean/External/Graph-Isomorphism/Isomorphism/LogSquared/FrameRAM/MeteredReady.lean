module

public import Isomorphism.LogSquared.FrameRAM.MeteredView
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryService

@[expose] public section

/-! # A passive solver without an external bound on the rank -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions DualAxis Summand.Assembly
attribute [local instance] restrict tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential
namespace PassiveView
variable {a : α → Node} {r W k cap : α → ℕ}
    (p : ∀ i, PassiveView (a i) (r i) (W i))
    {d : ∀ i, RegularOrder (p i).family.T (p i).Z}
    (h : RegularOrder.Read Γ d) (z : Data Γ a) (s : seedsAt p Γ d)
    (hr : Num Γ r) (hw : Num Γ W) (space : Num Γ cap)
    (fits : ∀ i, 2^(W i + (r i)^2) ≤ cap i)
    (hs : ∀ i, k i ≤ 2^r i) (bound : ∀ i, W i ≤ k i * r i)
    {c : Numbered.ink (targets p d) d} (tab : Numbered.Tables (targets p d) Γ d c)
    (alg : Nonunit.Visible Γ (fun i => (a i).scalarBasis))

include h z s hr hw space fits hs bound tab alg


theorem solveNumbered (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (run : Traversal) : Solved Γ a :=
  restore p h z s (compareAll (fun i => (p i).numbered (d i)) main cv pol Primary.service run
    hr hw space fits hs bound (equipped p h z s hr hw space fits hs bound tab alg))

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
