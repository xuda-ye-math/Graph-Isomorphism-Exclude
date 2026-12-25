module

public import Isomorphism.LogSquared.FrameRAM.RegularRoom

@[expose] public section

/-! # Pass from an original input to a complete numbered passive chart -/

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
attribute [local instance] restrict tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential
namespace Numbered

variable (p : α → Node) {d : ∀ i, RegularOrder (p i).v.P.T (p i).Y}

/-- A new panel only needs its own physical data. Coset intersection
on every further deletion is computed from the layout. -/
theorem equipped (ok : ∀ i, Group.IsSolvable (p i).passiveImage)
    (h : RegularOrder.Read Γ d)
    (entry : Entry Γ (targets p d) (fun i => (d i).sites.rows))
    {c : ink p d} (tab : Tables p Γ d c)
    (alg : Nonunit.Visible Γ (fun i => (p i).scalarBasis)) :
    Equipped Γ (targets p d) :=
  ⟨fun i => (d i).sites.rows,fun i => (d i).tail.rows,
    fun i => model (p i) (d i),fun i => room (p i) (d i) (ok i),fun i => (c i).book,
    entry,pointTests p h,(portTests p h).cuts,readyRoom p ok h,readBook p h tab,alg⟩

end Numbered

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

theorem equipped : Equipped Γ (targets p d) :=
  Numbered.equipped (targets p d) (fun i => (p i).solvable) h
    (numberedEntry p h z s hr hw space fits hs bound) tab alg

/-- This specialization takes a common bound on the ranks. The chart
construction above is uniform even when there is no such bound. -/
theorem atRank {n : ℕ} (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (build : Rebuild Γ (roundsFor r W) (fun i => (p i).family.widthSum)
      (fun i => W i + (r i)^2) n)
    (rank : ∀ i, (targets p d i).v.P.rank ≤ n) : Solved Γ a :=
  restore p h z s (compare (fun i => (p i).numbered (d i)) main cv pol hr hw space fits
    hs bound build (equipped p h z s hr hw space fits hs bound tab alg) rank)

end PassiveView

end Node

end GI.LogSquared.FrameRAM
end
