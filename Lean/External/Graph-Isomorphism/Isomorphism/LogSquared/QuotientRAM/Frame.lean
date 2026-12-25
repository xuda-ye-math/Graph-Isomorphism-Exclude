module

public import GIMachine.Quartic.Affine.Descent.View
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Next
public import Isomorphism.LogSquared.ExplicitRAM.Read

@[expose] public section

/-! # The chief refinement routine on an arbitrary permutation cover -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

/-- Only the permutation action is used. The zero-dimensional module
places no composition-factor restriction on the cover or its quotient. -/
abbrev Space := Fin 0 → ZMod 2

def silent : LinearRight (ZMod 2) c.group Space where
  act _ := LinearMap.id
  act_one _ := rfl
  act_mul _ _ _ := rfl

def frame : GI.Vector.Affine.Frame.{0,0,0} 2 (Fin m) 0 where
  G := c.group
  V := Space
  π := RightAction.ofPerm c.group.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact Subtype.val_injective
  points := List.finRange m
  full := List.mem_finRange
  gens := c.generators
  generated := c.generated
  action := silent c
  coords := ⟨[],[],Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩
  bounded := by
    let : Subsingleton (silent c).left.range :=
      ⟨fun a b => Subtype.ext (LinearEquiv.ext fun _ => Subsingleton.elim _ _)⟩
    exact GammaHat.of_subsingleton

abbrev act : (frame c).G →* Perm m := c.group.subtype

def view : Affine.Descent.View (frame c) (act c) where
  e := Equiv.refl _
  points := by simp [frame]
  action g y := by
    change (RightAction.ofPerm c.group.subtype).toPerm g y = c.group.subtype g y
    rw [RightAction.toPerm_ofPerm]

abbrev Node := (frame c).NormalNode

end GI.LogSquared.QuotientChief
end
