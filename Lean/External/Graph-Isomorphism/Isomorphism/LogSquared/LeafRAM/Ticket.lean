module

public import Isomorphism.LogSquared.LeafRAM.Adjust
public import Isomorphism.LogSquared.ExplicitRAM.Uniform

@[expose] public section

/-! # Matching on the whole group of a classified leaf -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.LogSquared.Feedback

/-- The bound on the permutation group is used for matching, never to
supply a source for the coordinate estimates. -/
structure Ticket (k : ℕ) extends Compare k where
  hd : 5 ≤ x.d
  bound : GammaHat x.d x.N.G

namespace Ticket
variable (t : Ticket k)

def number : GI.Faithful.Numbered (t.x.d + t.x.s) t.x.s t.x.N.G where
  action := t.x.act
  injective := t.x.view.faithful
  gens := t.x.N.gens
  generated := t.x.N.generated
  classBound := GammaHat.of_injective _ t.x.view.faithful (GammaHat.perm (X := Fin t.x.s) (by simp))

abbrev ident := MonoidHom.id t.x.N.G

theorem kernel_id : t.ident.ker = ⊥ := by ext a; simp [ident]

def hint : Hint t.x.d t.number t.ident :=
  Matching.base _ _ _ Function.surjective_id t.bound [] (by rw [t.kernel_id]; simp [listGroup])

abbrev table := t.toCompare.matrix main c pol

theorem visible : Visible t.ident (t.table main c pol) where
  fixed := by rw [t.kernel_id]; exact bot_le
  stable _ _ _ _ := by rw [t.kernel_id]; exact bot_le

def play :=
  Matching.solve t.hint main t.hd (Nat.le_add_right _ _) (t.visible main c pol)

def restore (f : Matching.Replies t.x.d) (hf : ∀ j : Internal t.x.d, j.Good (f j)) :
    Correction k main c pol where
  r := t.toCompare
  a := (t.play main c pol).run f
  exact := (Matching.solve_correct t.hint main t.hd (Nat.le_add_right _ _)
    (t.visible main c pol) f (fun j _ => hf j)).1

end Ticket

end GI.LogSquared.Wide.Wire.LeafPlay
end
