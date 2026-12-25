module

public import GIReduce.LogSquared.Coordinates.Joined
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Stationary

@[expose] public section

/-!
# One choice of dual representatives on each selected orbit
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Coordinates.SlotOrbit

variable {G X : Type} [Group G] {Y : X → Type} [∀ i, AddCommGroup (Y i)]
    [∀ i, Module E (Y i)] [∀ i, FiniteDimensional E (Y i)]
    {M : TensorMotion E Y G} (O : SlotOrbit M.π) {A : O.Rep → Type} [∀ j, Group (A j)]
    (R : ∀ j, Normalized E (A j) (Y (O.embed j)))


structure Representatives (chosen : O.Rep → Prop) where
  lines : ∀ j, chosen j → List (Fourth E (Dual E (Y (O.embed j))))
  vectors : ∀ j, chosen j → List (Fourth E (Y (O.embed j)))
  good : ∀ j h, FourthLines (R j).toProjectiveRight (lines j h)
  spans : ∀ j h, Spans E (vectors j h)

namespace Representatives

variable {O R} {chosen : O.Rep → Prop} [DecidablePred chosen]
    (B : Representatives O R chosen)

def identify (x : X) (j : O.Rep) (hx : O.kind x = j) : Y x ≃ₗ[E] Y (O.embed j) :=
  frame M O id (fun _ _ => rfl) j x hx

def atKind (x : X) (j : O.Rep) (hx : O.kind x = j) :
    Option (LineTable E (Fourth E (Y x))) :=
  if h : chosen j then
    some (LineTable.copy (identify x j hx) (B.good j h) (B.spans j h))
  else none

def table (x : X) := B.atKind x (O.kind x) rfl

theorem table_eq (x : X) (j : O.Rep) (hx : O.kind x = j) :
    B.table x = B.atKind x j hx := by subst j; rfl

theorem selected (x : X) : (B.table x).isSome = true ↔ chosen (O.kind x) := by
  rw [table,atKind]
  split <;> simp_all

end Representatives
end

end GI.LogSquared.Coordinates

