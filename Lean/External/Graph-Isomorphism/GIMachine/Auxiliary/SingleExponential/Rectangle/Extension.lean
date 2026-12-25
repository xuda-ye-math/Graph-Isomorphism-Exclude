module

public import GIReduce.Auxiliary.SingleExponential.Rectangle.Images
public import GIMachine.Auxiliary.SingleExponential.Central.Problem

@[expose] public section

/-!
# One of the two one-sided extensions

Choose the identity at the identity label and a centralizing lift on
the remaining labels. The signed choice uses the original prime basis
and the first prime axis, even for a larger center field.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Rectangle
open GI.Auxiliary.Projection GI.Position.Batches GI.FiniteAlgebra GI.Faithful Module MulOpposite

structure Extension where
  p : ℕ
  [prime : Fact p.Prime]
  G : Type
  [group : Group G]
  [decG : DecidableEq G]
  [finiteG : Finite G]
  T : Type
  [add : AddCommGroup T]
  [space : Module (ZMod p) T]
  [finite : Finite T]
  E : Family (ZMod p) G (RowEnd (ZMod p) T)
  [simple : IsSimpleRing E.coeff]
  d : IndexedBasis (ZMod p) E.coeff
  b : IndexedBasis (ZMod p) T
  positive : 0 < b.1

namespace Extension

attribute [instance] prime group decG finiteG add space finite simple

variable (t : Extension)

abbrev F := ZMod t.p
abbrev M := RowEnd t.F t.T

instance finiteM : Finite t.M := row_finite _ _

def axes : Lifts.Space where
  p := t.p
  F := Center t.E.coeff
  V := t.T
  n := t.b.1
  positive := t.positive
  b := t.b.2

variable (hs : Forest.Series t.G)

def adjusted : Adjustment t.E :=
  let _ := hs.perfect
  sectionOf t.E t.d.2 t.b.2

def signed : SignedSide t.E :=
  let a := t.adjusted hs
  a.signed (Central.Matrices.signed a.action a.identity t.b.2 ⟨0,t.positive⟩ hs)

variable {m : ℕ} (u : t.G →* Perm m) (hu : Function.Injective u)

def problem : Lifts.Problem where
  s := t.axes
  v := Lifts.view u hu
  ρ := (t.adjusted hs).action
  one := (t.adjusted hs).identity
  finite := t.finiteG
  hs := hs

def raw (g : t.G) := rowUnit ((t.adjusted hs).action.act g)

theorem raw_valid (g : t.G) :
    Model.Matches (t.adjusted hs).action g (t.raw hs g) :=
  ⟨1,fun x => by rw [Units.val_one,one_smul]; rfl⟩

theorem evaluate (g : t.G) (x : t.T) :
    push x ((t.signed hs).lift g).matrix =
      push (show (t.problem hs u hu).s.V from x) ((t.problem hs u hu).signed.matrix g) :=
  (t.adjusted hs).evaluate _ _ _

end Extension

end GI.RAM.Auxiliary.SingleExponential.Components
