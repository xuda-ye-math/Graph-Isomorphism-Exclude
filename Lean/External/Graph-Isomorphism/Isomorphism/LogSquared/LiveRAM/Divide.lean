module

public import Isomorphism.LogSquared.LiveRAM.Reached

@[expose] public section

/-! # Certifying the selected top or active script at either source frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z
variable {g : Internal x.d} {H : Frame g} {work calls : ℕ}
    (ht : H.Exact) (q : Item H x.hd) (r : Equations.Request q 0)
    (fee : ℕ) (C : Contracts)

local notation "stage" => childInput (x := x) H ht

theorem divide (hi : Inside stage q)
    (lo : Equations.Active (F := H) (hd := x.hd) go 0 work calls)
    (up : Equations.TopCases (hd := x.hd) go ht 0 work calls)
    (high : ∀ ho, Supported N h E P f e z extra
      (up q r ho (r.large_top ht ho)) (C.top stage q r ho))
    (low : ∀ ha, Supported N h E P f e z extra (lo q r ha) (C.active stage q r)) :
    Supported N h E P f e z extra (Equations.divide go ht fee lo up q r)
      (C.result stage q r) := by
  apply divide_case
  · intro ho
    apply (high ho).imp
    intro y s hy
    refine ⟨hi,?_⟩
    rw [dite_eq_left ho]
    exact ⟨y,rfl,hy⟩
  · intro ha
    apply (low ha).imp
    intro y s hy
    refine ⟨hi,?_⟩
    rw [dite_eq_right ha]
    exact hy

end GI.LogSquared.Wide.Wire.LivePlay
end
