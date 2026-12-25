module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyStopEntry
public import Isomorphism.LogSquared.FrameRAM.ChannelOnce

@[expose] public section

/-! # Close the last product directly and expose a metered continuation before it -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.LogSquared.Positions
namespace Stop
open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower coeffAlg coeffTower oppTower
variable {s : α → Stop} {W B r b : α → ℕ} {j : ℕ}
    (h : Read Γ (fun i => (s i).w.a))
    (z : Data Γ (fun i => (s i).before))
    (m : ∀ i, Meter (s i).w.t (W i) (B i) j (r i) (s i).root.profile)
    (lease : Num Γ b) (pay : ∀ i, 2^B i ≤ b i)
include h z

theorem once (answer : Solved Γ (fun i => (s i).child)) :
    Solved Γ (fun i => (s i).before) := by
  obtain ⟨q,hq,ok⟩ := answer
  have k := channel (s := s) h z
  refine ⟨fun i => (s i).ride.channel.back (q i),k.once q hq,fun i => ?_⟩
  exact ((s i).ride.channel.exact_back _).trans
    ((congrArg (Set.preimage (s i).ride.channel.f) (ok i)).trans (s i).ride.exact.symm)

include m lease pay in
theorem finish (last : j+1 = 8) (width : ∀ i, W i ≤ B i) :
    Solved Γ (fun i => (s i).before) := by
  apply once (s := s) h z
  have data := Ride.childData (r := fun i => (s i).ride) (channel (s := s) h z) z
  exact data.lastImage (fun i => (s i).ride.solvable) (weights (s := s) h).test
    lease (fun i => (Nat.pow_le_pow_right (by decide) (width i)).trans (pay i))
      (fun i => (s i).finalSize (m i) last)

include m lease pay in
theorem resume (width : ∀ i, W i ≤ B i)
    (ht : Num Γ (fun i => (s i).w.t)) (hr : Num Γ r)
    (alg : Nonunit.Visible Γ (fun i => (s i).before.scalarBasis))
    (next : j+1 ≠ 8 →
       (∀ i, Meter (s i).w.t (W i) (B i) (j+1) (nextRadius (r i)) (s i).child.profile) →
       Equipped Γ (fun i => (s i).child) → Solved Γ (fun i => (s i).child)) :
    Solved Γ (fun i => (s i).before) := by
  by_cases last : j+1 = 8
  · exact finish (s := s) h z m lease pay last width
  exact once (s := s) h z (next last (fun i => (s i).afterMeter (m i))
    (equipped (s := s) h m ht hr lease pay z alg))
end Stop
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
