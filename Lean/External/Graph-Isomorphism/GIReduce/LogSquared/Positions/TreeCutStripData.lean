module

public import GIReduce.LogSquared.Positions.TreeCutStripFamily

@[expose] public section

/-!
# A presented simple matrix component with its own finite scalar extension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {p : ℕ} [Fact p.Prime] {G K : Type} [Group G] [Group K]

structure Component (p : ℕ) [Fact p.Prime] (G : Type) [Group G] where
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
  laws : RawLaws A u a d
  m : Arrays F R W V
  n : Arrays F R W V

attribute [instance] Component.field Component.finite Component.base Component.eq
  Component.addV Component.spaceV Component.dimV Component.addR Component.spaceR
  Component.dimR Component.addW Component.spaceW Component.dimW

variable (b : Component p G)

def componentSet := rawLabels b.A b.u b.a b.d b.m b.n

def componentSize := finrank (ZMod p) b.F * finrank b.F ((b.R × b.W) →ₗ[b.F] b.V)

theorem component_size :
    componentSize b = b.e * ((finrank b.F b.R + finrank b.F b.W) * finrank b.F b.V) := by
  rw [componentSize,Stack.charge,Module.finrank_prod,finrank_eq_card_basis b.basis,
    Fintype.card_fin]

structure Tools (b : Component p G) (K : Type) [Group K] where
  supply : Supply b.F K
  split : Splitter b.F

end Cut

end Mixed
end GI.LogSquared.Positions
end

