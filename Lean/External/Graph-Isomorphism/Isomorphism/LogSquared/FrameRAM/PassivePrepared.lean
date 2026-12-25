module

public import Isomorphism.LogSquared.FrameRAM.PassiveSingleton

@[expose] public section

/-! # Compute the algebra, generators and one-point base for a terminal family -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}
open GI.LogSquared.Wide.Wire.CoordinatePlay

attribute [local instance] coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential
namespace Profile.Layout

variable {r W u : α → ℕ} {x : ∀ i, (a i).profile.Record (r i) (W i) (u i)}
    (p : ∀ i, Profile.Layout (x i)) (m : ∀ i, (a i).Model)
    (hr : ∀ i, 0 < r i) (h : ∀ i, (a i).Unmarked)

structure Prepared (Γ : Formula.Context α) (v : α → Node) : Prop where
  data : Data Γ v
  algebra : Nonunit.Visible Γ (fun i => (v i).scalarBasis)
  points : ∃ y : ∀ i, (v i).Y, PointsRead Γ v (fun i => [y i])
  solvable : ∀ i, Group.IsSolvable (v i).passiveImage

theorem prepared (s : Data Γ a) (c : Nonunit.Visible Γ (fun i => (a i).scalarBasis))
    (z : ∀ i, Nonempty (x i).Z) (hz : ∀ i, Subsingleton (x i).Z) :
    Prepared Γ (nodes p m hr h) :=
  ⟨computed p m hr h s,c,⟨fun i => (z i).some,trivialPoints
    (a := nodes p m hr h) (fun i => (z i).some) hz⟩,
    fun i => (charts p m hr h i).solvable⟩

theorem Prepared.short {v : α → Node} (f : Prepared Γ v)
    (active : ∀ i, Subsingleton (∀ j, (v i).v.P.T j)) : Solved Γ v := by
  apply f.data.solvable
  intro i
  have _ := f.solvable i
  have inj : Function.Injective (v i).passiveMap := by
    apply Unmarked.faithful
    intro g j
    exact congrFun ((active i).allEq (fun k => (v i).labels k g) 1) j
  exact Group.isSolvable_of_isSolvable_injective
    (show Function.Injective (v i).passiveMap.rangeRestrict from
      fun _ _ e => inj (congrArg Subtype.val e))

end Profile.Layout

end Node

end GI.LogSquared.FrameRAM
end
