module

public import Isomorphism.LogSquared.FrameRAM.PassiveMeet

@[expose] public section

/-! # Present the terminal comparison using only the original subgroup and its ordered action -/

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

open Profile.Layout
variable {r W u : α → ℕ}

/-- The new action is determined on the surviving subgroup. The presentation
of the larger product must still be computed to recurse on its subpanels. -/
theorem Equipped.terminalBranch (w : Equipped Γ a) (hr : ∀ i, 0 < r i)
    (atBase : ∀ i, (a i).profile.Single (r i) (W i) (u i))
    (h : ∀ i, (a i).Unmarked)
    (run : ∀ (x : ∀ i, (a i).profile.Record (r i) (W i) (u i))
        (p : ∀ i, Profile.Layout (x i)) (m : ∀ i, (a i).Model)
        (R : ∀ i, Model.Room (m i)),
      Model.Ready Γ (p := m) R →
      (∀ i, Subsingleton (x i).Z) →
      Prepared Γ (nodes p m hr h) →
      Intersections Γ (a := nodes p m hr h) (fun i => (R i).meets) →
      Solved Γ (nodes p m hr h)) : Solved Γ a := by
  choose x hx using atBase
  let p := fun i => (hx i).1.some
  obtain ⟨l,ys,m,R,D,entry,_,_,ready,_,c⟩ := w
  have s := prepared p m hr h entry.toData c (fun i => (hx i).2.1) (fun i => (hx i).2.2)
  have t : Intersections Γ (a := nodes p m hr h) (fun i => (R i).meets) :=
    intersections p m hr h (f := fun i => (R i).meets)
      (Model.Ready.meets (p := m) (R := R) ready)
  exact Profile.Layout.restored p m hr h (run x p m R ready (fun i => (hx i).2.2) s t)

end Node

end GI.LogSquared.FrameRAM
end
