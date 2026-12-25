module

public import Isomorphism.LogSquared.CompactRAM.Policy
public import Isomorphism.LogSquared.Top.Solver

@[expose] public section

/-! # The ordinary network at zero retains both price bounds -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CompactPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build (cover wire view)
open GI.Vector.Affine (Principal)
open GI.LogSquared.Feedback

open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k : ℕ}

variable {α : Type} {Γ : Formula.Context α}

open GI.Bound GI.LogSquared.Models GI.LogSquared.Coordinates.Native
open GI.Faithful.Ordinary GI.LogSquared.Wide.Focused Track

abbrev depth := Top.depth
abbrev width := Top.span depth
abbrev budget (b : ℕ) := Top.funded depth b
abbrev steps (r : GI.Tables.Rates) (a b f : ℕ) := Top.frameWork r a b 0 f
abbrev calls := Top.frameCalls
abbrev pendingWork (r : GI.Tables.Rates) (b : ℕ) :=
  Equations.branches (budget b) (Top.inner r depth width (budget b))

variable (r : GI.Tables.Rates) (a b f : ℕ)

theorem enough : 0 < depth := Nat.succ_pos _

theorem breadth : Early.required depth ≤ width := by unfold width Top.span; omega

theorem order : max GI.LogSquared.Models.orderPower 32 ≤ width + 1 := by
  unfold width Top.span; omega

theorem comparison :
    Hierarchy.comparisonWork r depth width a (budget b) ≤ steps r a b f :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem frequency : Hierarchy.comparisonCalls r depth width ≤ calls r :=
  le_max_left _ _

theorem exponent :
    Equations.exponent depth (Top.smallA 0 f) (Top.smallB 0 f) (pendingWork r b) ≤
      steps r a b f :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem pay (x : Wire.Job) : Cost.workFee x.j b ≤ Cost.workFee x.j (budget b) :=
  Cost.embed (le_max_left _ _) (le_max_left _ _)

end GI.LogSquared.Wide.Wire.CompactPlay
end
