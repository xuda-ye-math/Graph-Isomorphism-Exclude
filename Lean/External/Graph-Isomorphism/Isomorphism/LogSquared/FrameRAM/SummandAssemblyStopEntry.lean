module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyStopTables

@[expose] public section

/-! # Pay for the exact next cutoff and give the child its full machine interface -/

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
    (m : ∀ i, Meter (s i).w.t (W i) (B i) j (r i) (s i).root.profile)
    (ht : Num Γ (fun i => (s i).w.t)) (hr : Num Γ r)
    (lease : Num Γ b) (pay : ∀ i, 2^B i ≤ b i)

include h m ht hr in
theorem cutoff : Num Γ (fun i => (s i).child.z.M) := by
  have a := weights (s := s) h
  have radius := nextRadius_num (hr.congr fun i => (m i).exact_radius.symm)
  have t := ht.congr fun i => (m i).score.1.symm
  exact FrameRAM.Meter.threshold a.amount (radius.mul (t.add (Num.const _ 1)))
    ((Num.const _ (pairRate 1)).mul (Cap.fixed_power ht 14))

include h m ht hr lease pay in
theorem entry (z : Data Γ (fun i => (s i).before)) :
    Entry Γ (fun i => (s i).child) (fun i => (s i).order.sites.rows) := by
  have u := cutoff (s := s) h m ht hr
  have v := Ride.childData (r := fun i => (s i).ride) (channel (s := s) h z) z
  refine ⟨v,weights (s := s) h,u,GI.RAM.First.Quartic.Terminal.twoPow u
    (Cap.fixed_power lease (roundScan (j+1))) ?_⟩
  intro i
  have low : (s i).child.z.M ≤ scanBits (s i).child.z := by unfold scanBits; omega
  exact Division.power (low.trans ((s i).afterMeter (m i)).price) (pay i)

include h m ht hr lease pay in
theorem equipped (z : Data Γ (fun i => (s i).before))
    (alg : Nonunit.Visible Γ (fun i => (s i).before.scalarBasis)) :
    Equipped Γ (fun i => (s i).child) :=
  Ride.equipped (r := fun i => (s i).ride) (sceneRead (w := fun i => (s i).w) h)
    (entry (s := s) h m ht hr lease pay z) (tables (s := s) h) alg
end Stop
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
