module

public import GIReduce.LogSquared.Positions.TreeCutTopOrbit

@[expose] public section

/-!
# Block coordinates before verifying their transport laws
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections MulOpposite
variable {C F G : Type} [Ring C] [Field F] [Group G] [Algebra F C] [Module.Finite F C]
    (M : Layer Cᵐᵒᵖ F G)
variable [Finite F] [Finite G]
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {J : Type}

structure BlockForm (p : ℕ) [Fact p.Prime] (G : Type) [Group G] where
  F : Type
  [field : Field F]
  [finite : Finite F]
  [base : Algebra (ZMod p) F]
  [eq : DecidableEq F]
  e : ℕ
  basis : Basis (Fin e) (ZMod p) F
  V : Type
  [addV : AddCommGroup V]
  [spaceV : Module F V]
  [dimV : FiniteDimensional F V]
  R : Type
  [addR : AddCommGroup R]
  [spaceR : Module F R]
  [dimR : FiniteDimensional F R]
  W : Type
  [addW : AddCommGroup W]
  [spaceW : Module F W]
  [dimW : FiniteDimensional F W]
  A : Strip F G V W
  u : G → (R →ₗ[F] V)
  a : G → (End F R)ˣ
  d : G → (W →ₗ[F] R)

attribute [instance] BlockForm.field BlockForm.finite BlockForm.base BlockForm.eq
  BlockForm.addV BlockForm.spaceV BlockForm.dimV BlockForm.addR BlockForm.spaceR
  BlockForm.dimR BlockForm.addW BlockForm.spaceW BlockForm.dimW

abbrev RowsOf (a : BlockForm p G) := Arrays a.F a.R a.W a.V
abbrev RingOf (a : BlockForm p G) := columnRing a.F a.R a.W

abbrev rowModule (a : BlockForm p G) : Module (ZMod p) (RowsOf a) :=
  Module.compHom (RowsOf a) (algebraMap (ZMod p) a.F)

variable (b : J → BlockForm p G)

def formula (i : J) (m : RowsOf (b i)) (g : G) :=
  rawMove (b i).A (b i).u (b i).a (b i).d m g

structure ChartData where
  π : Cᵐᵒᵖ →+* (∀ i, RingOf (b i))
  onto : Function.Surjective π
  rad : RingHom.ker π ≤ Ring.jacobson Cᵐᵒᵖ
  corner : ∀ i, Ideal.map (componentMap π i) (allowed M) =
    cornerIdeal (b i).F (b i).R (b i).W
  o : Origin M
  l : OriginLift M o
  σ : G → correctedGroup M
  hσ : Function.RightInverse σ (forgetCorrection M)
  E :
    letI : ∀ i, Module (ZMod p) (RowsOf (b i)) := fun i => rowModule (b i)
    letI : Module (ZMod p) (bandImage M) :=
      Module.compHom (bandImage M) (algebraMap (ZMod p) F)
    (bandImage M) ≃ₗ[ZMod p] (∀ i, RowsOf (b i))
  mul : ∀ i (a : Cᵐᵒᵖ) v, E (a • v) i = columnEffect (π a i) (E v i)
  rep : ∀ i v g, E (topRead M o ((correctedAction M).act v (σ g))) i =
    formula b i (E (topRead M o v) i) g

end Cut

end Mixed
end GI.LogSquared.Positions
end

