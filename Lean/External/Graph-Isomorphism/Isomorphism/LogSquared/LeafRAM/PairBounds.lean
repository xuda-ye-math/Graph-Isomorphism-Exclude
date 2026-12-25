module

public import Isomorphism.LogSquared.LeafRAM.Pairs

@[expose] public section

/-! # The zero test and ordinary ticket share one time bound -/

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

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback
open GI.RAM.First.Quartic.Inflation.Affine.Induced

namespace Pair
variable {l : ℕ} (S : Explicit.Wire.Service (l+1)) (u : Pair k)

abbrev size := u.input.length

def work := if h : u.singular then u.size else (u.ticket h).work main c pol

theorem body_le : u.body.length ≤ u.work main c pol := by
  rw [work]
  split
  · exact (Nat.le_add_left _ _).trans (List.length_append ..).symm.le
  next h => exact (u.ticket h).body_le.trans ((u.ticket h).before_le main c pol)

theorem paid (build : RecoveryPlay.Renders) (k : ℕ) :
    Paid size (fun u : Pair k => u.x.d) (work main c pol) := by
  obtain ⟨a,b,f⟩ := Ticket.paid main c pol build k
  obtain ⟨s,t,g⟩ := Paid.input size (fun u : Pair k => u.x.d)
  refine ⟨s+a,t+b+1,fun i => ?_⟩
  have claim : work main c pol i ≤ i.size + LogSquaredBudget a b i.size i.x.d := by
    rw [work]
    split
    · exact Nat.le_add_right _ _
    next h => exact (f (i.ticket h)).trans (Nat.le_add_left _ _)
  exact claim.trans (LogSquaredBudget.sum (g i) le_rfl)

theorem no_calls (h : u.singular) : (u.solve main c pol S).1 = [] := by
  rw [solve,dite_eq_left h]

theorem calls (h : ¬ u.singular) :
    (u.solve main c pol S).1 = (u.ticket h).calls main c pol S := by
  simp only [solve,dite_eq_right h,Ticket.calls]

theorem callCount (k : ℕ) :
    Paid (work main c pol) (fun u : Pair k => u.x.d)
      (fun u => (u.solve main c pol S).1.length) := by
  obtain ⟨a,b,f⟩ := Ticket.number_calls main c pol S k
  refine ⟨a,b,fun i => ?_⟩
  dsimp only
  by_cases h : i.singular
  · rw [no_calls _ _ _ _ _ h]
    exact Nat.zero_le _
  rw [calls _ _ _ _ _ h,work,dite_eq_right h]
  exact f (i.ticket h)

theorem questions (z : Bits × Bits) (hz : z ∈ (u.solve main c pol S).1) :
    z.1.length ≤ (u.work main c pol+2)^11 := by
  by_cases h : u.singular
  · rw [no_calls _ _ _ _ _ h] at hz
    exact (List.not_mem_nil hz).elim
  rw [calls _ _ _ _ _ h] at hz
  rw [work,dite_eq_right h]
  exact ((u.ticket h).session S).questions main c pol z hz

def price := LogSquaredBudget S.a (13*S.b) (u.work main c pol) u.x.d

theorem child (z : Bits × Bits) (hz : z ∈ (u.solve main c pol S).1) :
    Charge S.code (l+1) (header u.x.d z.1) z.2 (u.price main c pol S) := by
  by_cases h : u.singular
  · rw [no_calls _ _ _ _ _ h] at hz
    exact (List.not_mem_nil hz).elim
  rw [calls _ _ _ _ _ h] at hz
  rw [price,work,dite_eq_right h]
  exact (u.ticket h).children main c pol S z hz

end Pair

end GI.LogSquared.Wide.Wire.LeafPlay
end
