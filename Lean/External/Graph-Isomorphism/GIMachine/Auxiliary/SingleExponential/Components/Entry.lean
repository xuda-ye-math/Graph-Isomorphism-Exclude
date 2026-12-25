module

public import GITheory.Auxiliary.SingleExponential.Components.Fixed
public import GIMachine.Auxiliary.SingleExponential.Double.OrbitEntry

@[expose] public section

/-!
# A fixed rectangle over a translated movement subgroup

The right and left matrices vary over the same permutation labels.
The vector basis is the only dimension charged to the subproblem.
The larger ambient and one-sided bases are retained for a new choice
of lifts after every change of subgroup.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

abbrev imageSimple {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (C : Subalgebra F (RowEnd F V)) := IsSimpleRing C

structure Entry where
  p : ℕ
  [prime : Fact p.Prime]
  G : Type
  [group : Group G]
  [decG : DecidableEq G]
  X : Type
  [letters : Fintype X]
  [decX : DecidableEq X]
  D : Tables.Subset.Domain X
  π : G →* Equiv.Perm X
  inj : Function.Injective π
  gens : List G
  top : listGroup gens = ⊤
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

namespace Entry

attribute [instance] prime group decG letters decX ring alg simpleRight simpleLeft

variable (e : Entry)

instance based : Module.Finite (ZMod e.p) e.W := Module.Finite.of_basis e.ambient.2
instance finite : Finite e.W := Module.finite_of_finite (ZMod e.p)
instance finiteG : Finite e.G := Finite.of_injective _ e.inj

abbrev F := ZMod e.p
abbrev goal := solutions e.P e.R e.x.val e.y.val

def read : Instance where
  G := e.G
  X := e.X
  π := e.π
  D := ⟨e.D,e.inj⟩
  T := e.goal
  ht := ternary e.P e.R _ _
  M := e.vBasis.1
  hM := e.positive

abbrev degree := e.read.degree
abbrev dimension := e.read.M

def listed := compressWith e.read.D.test e.gens

theorem listed_top : listGroup e.listed = ⊤ :=
  (listGroup_compressWith e.read.D.correct e.gens).trans e.top

theorem short : 2 ^ e.listed.length ≤ Nat.card e.G :=
  let : Finite e.read.G := e.read.D.finite
  (compressWith_order e.read.D.correct e.gens).trans (Subgroup.card_le_card_group _)

theorem length : e.listed.length ≤ e.degree^2 :=
  Adaptive.short_length e.read e.short

end Entry
end GI.RAM.Auxiliary.SingleExponential.Components
