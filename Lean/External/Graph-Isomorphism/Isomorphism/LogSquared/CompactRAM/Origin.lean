module

public import Isomorphism.LogSquared.CompactRAM.Concrete

@[expose] public section

/-! # From the fixed ordinary network to the origin comparison interface -/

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
variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A C : Monomial) (a b : ℕ)

open GI.Quartic.OrdinaryRAM (AuxWire)
open GI.LogSquared.CoreRAM

variable (P : Projections (Top.policy A C) width) (f : Responses) (e : ℕ)
local notation "S" => networks main cov pol B r A C a b


theorem routed_at_zero (run : Concrete main cov pol B r A C a b P f e) :
    Routed A C order breadth le_rfl (comparison r a b B.fee) (frequency r) S P f e
      (solver main cov pol B) (priced main cov pol B) (exponent r a b B.fee) enough := by
  intro β Δ y hy h
  obtain ⟨E,K,U,rest,R,I,hk,hu,read,prog,along,body,aux⟩ := run y hy h
  refine ⟨E,K,U,fun t => Cost.workFee (y t).j b,fun t => pay b (y t),
    rest,R,I,hk,hu,read,three prog _,along,?_,aux⟩
  intro t z live pointwise
  exact ⟨_,linked main cov pol B r A C a b (y t) (h t) z,body t z live pointwise⟩

theorem comparisons (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (run : Concrete main cov pol B r A C a b P f e) :
    ComparisonServices S P f e :=
  origin_services A C order breadth le_rfl (comparison r a b B.fee) (frequency r) S P f e hf
    (routed A C order breadth le_rfl (comparison r a b B.fee) (frequency r) S P f e
      (solver main cov pol B) (priced main cov pol B) (exponent r a b B.fee) enough
      (routed_at_zero main cov pol B r A C a b P f e run))

end GI.LogSquared.Wide.Wire.CompactPlay
end
