module

public import Isomorphism.LogSquared.LeafRAM.Channel

@[expose] public section

/-! # Pricing the full table and the faithful degree on the original input -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

namespace Ticket

variable (t : Ticket k)

def input := header t.x.d t.toCompare.packet

def size := t.input.length

def work := t.size + t.x.s + (t.table main c pol).measure t.number

theorem before_le : t.size ≤ t.work main c pol :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem degree_le : t.x.d ≤ t.size := by
  simp only [size,input,header,List.length_append,Codec.nat_length]
  omega

theorem body_le : t.toCompare.packet.length ≤ t.size :=
  Nat.le_add_left _ _ |>.trans (List.length_append ..).symm.le

include main c pol in
theorem count (k : ℕ) : Executes (fun t : Ticket k => t.x.d)
    (fun t => t.toCompare.packet) (fun t => Codec.nat.put t.x.s) := by
  apply execute
  intro α Γ t w
  obtain ⟨h,_⟩ := Compare.readBoth main c pol (z := fun i => (t i).toCompare)
    (w := fun _ => []) w
  exact h.data.degree.put

theorem paid (build : RecoveryPlay.Renders) (k : ℕ) :
    Paid size (fun t : Ticket k => t.x.d) (work main c pol) := by
  obtain ⟨P,a,b,run⟩ := Compare.measured main c pol build k
  obtain ⟨Q,u,v,get⟩ := count main c pol k
  have ambient : Paid size (fun t : Ticket k => t.x.d) (fun t => t.x.s) := by
    refine ⟨u,v,?_⟩
    intro t
    obtain ⟨_,_,_,_,fee⟩ := get t
    rw [Codec.nat_length] at fee
    exact (Nat.le_succ _).trans ((Nat.le_add_left _ _).trans fee)
  have packed : Paid size (fun t : Ticket k => t.x.d)
      (fun t => (t.toCompare.output main c pol).length) := by
    refine ⟨a,b,?_⟩
    intro t
    obtain ⟨_,_,_,_,fee⟩ := run t.toCompare
    exact (Nat.le_add_left _ _).trans fee
  exact ((Paid.input _ _).add ambient).add ((Paid.const _ _ 16).add packed)

end Ticket

end GI.LogSquared.Wide.Wire.LeafPlay
end
