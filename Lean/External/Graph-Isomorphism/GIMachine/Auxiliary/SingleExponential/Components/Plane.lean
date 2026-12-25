module

public import GIMachine.Auxiliary.SingleExponential.Components.Entry

@[expose] public section

/-!
# A fixed comparison before attaching its permutation labels

A singleton uses the currently displayed label group. A translated
entry uses a movement stabilizer. Separating the linear data keeps
the permutation action and its ordered letters definitionally equal
to those of the enclosing frame in both cases.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

structure Plane (p : ℕ) [Fact p.Prime] (G : Type) [Group G] where
  W : Type
  [ring : Ring W]
  [alg : Algebra (ZMod p) W]
  P : Family (ZMod p) G W
  R : Family (ZMod p) G W
  V : Submodule (ZMod p) W
  U : Submodule (ZMod p) W
  L : Submodule (ZMod p) W
  fixed : Fixed P R V U L
  [simpleRight : imageSimple fixed.rightAct.range]
  [simpleLeft : imageSimple fixed.leftAct.range]
  x : V
  y : V
  ambient : IndexedBasis (ZMod p) W
  vBasis : IndexedBasis (ZMod p) V
  uBasis : IndexedBasis (ZMod p) U
  lBasis : IndexedBasis (ZMod p) L
  aBasis : IndexedBasis (ZMod p) P.coeff
  bBasis : IndexedBasis (ZMod p) R.coeff
  positive : 0 < vBasis.1

namespace Plane

attribute [instance] ring alg simpleRight simpleLeft

variable {p : ℕ} [Fact p.Prime] {G X : Type} [Group G]
    [Fintype X] [DecidableEq X] (B : Plane p G)

instance based : Module.Finite (ZMod p) B.W := Module.Finite.of_basis B.ambient.2
instance finite : Finite B.W := Module.finite_of_finite (ZMod p)

abbrev dimension := B.vBasis.1
abbrev goal := solutions B.P B.R B.x.val B.y.val

def entry [DecidableEq G] (D : Tables.Subset.Domain X) (π : G →* Equiv.Perm X)
    (inj : Function.Injective π) (l : List G) (hl : listGroup l = ⊤) : Entry where
  p := p
  G := G
  X := X
  D := D
  π := π
  inj := inj
  gens := l
  top := hl
  W := B.W
  P := B.P
  R := B.R
  V := B.V
  U := B.U
  L := B.L
  fixed := B.fixed
  x := B.x
  y := B.y
  ambient := B.ambient
  vBasis := B.vBasis
  uBasis := B.uBasis
  lBasis := B.lBasis
  aBasis := B.aBasis
  bBasis := B.bBasis
  positive := B.positive

end Plane

end GI.RAM.Auxiliary.SingleExponential.Components
