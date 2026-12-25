module

public import GIMachine.Auxiliary.SingleExponential.Components.Comparison
public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Family
public import Isomorphism.SingleExponential.Auxiliary.Components.Packet

@[expose] public section

/-!
# Installing a rectangle on any fixing subgroup

The new generator matrices are evaluated from the two original
generator lists. A different section at either endpoint gives the
same solution set. The two effective images are simple before any
choice of matrix units.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

open GI.Position.Equalizer

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] (q : Comparison p G X W)

abbrev u : G →* Perm (Fintype.card X) :=
  (Ordered.number q.D).permCongrHom.toMonoidHom.comp q.π

omit [DecidableEq G] [Finite W] in
theorem faithful : Function.Injective q.u := (Ordered.number q.D).permCongrHom.injective.comp q.inj

abbrev evaluated (P : Family (ZMod p) G W) :=
  Lift.value q.u q.faithful q.ambient.2 P q.gens

theorem allowed (P : Family (ZMod p) G W) (g : G) : P.allows g (q.evaluated P g) :=
  Lift.allowed q.u q.faithful q.ambient.2 P q.gens q.top g

variable {H : Type} [Group H] (f : H →* G) (z : q.Address)
    (hk : ∀ a, (motion q.P q.R).act z (f a) = z)

def system (P : Family (ZMod p) G W) : Family (ZMod p) H W :=
  (P.reindex f).refresh (q.evaluated P ∘ f) (fun a => q.allowed P (f a))

theorem system_iff (x y : W) :
    solutions (q.system f q.P) (q.system f q.R) x y =
      solutions (q.P.reindex f) (q.R.reindex f) x y :=
  refreshed (P := q.P.reindex f) (R := q.R.reindex f)
    _ _ (fun a => q.allowed q.P (f a)) (fun a => q.allowed q.R (f a)) x y

include hk in
theorem installed :
    Fixed (q.system f q.P) (q.system f q.R) (q.space z) (q.rightSpace z) (q.leftSpace z) := by
  let K := (motion q.P q.R).stabilizer z
  let t := f.codRestrict K hk
  have old : Fixed (q.P.reindex f) (q.R.reindex f) (q.space z) (q.rightSpace z) (q.leftSpace z) :=
    (q.invariant.fixed z K le_rfl).reindex t
  exact old.refresh _ _ (fun a => q.allowed q.P (f a)) (fun a => q.allowed q.R (f a))

variable [DecidableEq H] (hf : Function.Injective f) (l : List H) (hl : listGroup l = ⊤)
    (x y : q.space z) (pos : 0 < (q.vb z).1)

def install : Entry where
  p := p
  G := H
  X := X
  D := q.D
  π := q.π.comp f
  inj := q.inj.comp hf
  gens := l
  top := hl
  W := W
  P := q.system f q.P
  R := q.system f q.R
  V := q.space z
  U := q.rightSpace z
  L := q.leftSpace z
  fixed := q.installed f z hk
  simpleRight := q.invariant.right_simple z ((motion q.P q.R).stabilizer z) le_rfl
  simpleLeft := q.invariant.left_simple z ((motion q.P q.R).stabilizer z) le_rfl
  x := x
  y := y
  ambient := q.ambient
  vBasis := q.vb z
  uBasis := q.ub z
  lBasis := q.lb z
  aBasis := q.aBasis
  bBasis := q.bBasis
  positive := pos

theorem install_goal :
    (q.install f z hk hf l hl x y pos).goal =
      solutions (q.P.reindex f) (q.R.reindex f) x.val y.val :=
  q.system_iff f x.val y.val

theorem install_dimension :
    (q.install f z hk hf l hl x y pos).dimension = (q.vb z).1 := rfl

end Comparison
end GI.RAM.Auxiliary.SingleExponential.Components
