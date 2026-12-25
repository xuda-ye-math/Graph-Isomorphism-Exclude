module

public import Isomorphism.LogSquared.CompactRAM.Origin

@[expose] public section

/-! # The short ordinary network in the shared explicit-action driver -/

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


variable (t : ℕ) (D : Direct (cutoff (params (Top.policy A C) width e).domains))

abbrev driver :=
  responses (Wire.family (networks main cov pol B r A C a b) rfl Top.fits t) P e D

theorem installed (proj : Projector P (k+1+1+1))
    (port : FaithfulPort (driver main cov pol B r A C a b P e t D) (k+1+1+1))
    (run : Concrete main cov pol B r A C a b P (driver main cov pol B r A C a b P e t D) e) :
    Explicit.Uniform :=
  installed_comparisons S rfl Top.fits t P e D proj port
    (comparisons main cov pol B r A C a b P _ e (responses_good _ P e D) run)

end GI.LogSquared.Wide.Wire.CompactPlay
end
