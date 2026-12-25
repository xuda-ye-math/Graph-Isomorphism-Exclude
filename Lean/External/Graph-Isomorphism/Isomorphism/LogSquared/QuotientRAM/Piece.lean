module

public import Isomorphism.LogSquared.QuotientRAM.Program
public import GIMachine.First.Affine.Chart.Seed.Result
public import GIMachine.First.Affine.Chart.Orbit.Representatives
public import GIReduce.Table.Fixed.Coordinates.Reach

@[expose] public section

/-! # A chief factor with no auxiliary permutation action -/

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

open GI.Tables.Fixed GI.ChiefStep

/-- Supply the two endpoint lists of a nonabelian chief section in the
original permutation group. No factor of the section is part of the input. -/
structure Piece where
  group : Subgroup c.group
  [normal : group.Normal]
  gens : List c.group
  generated : listGroup gens = group
  chief : ChiefStep c.denominator group
  nonabelian : ¬ IsMulCommutative (sectionGroup c.denominator group)

attribute [instance] Piece.normal

def numbered : Numbered m m c.group where
  action := c.group.subtype
  injective := Subtype.val_injective
  gens := (frame c).domain.reduce c.generators
  generated := ((frame c).domain.reduce_eq _).trans c.generated
  classBound := (GammaHat.perm (Fintype.card_fin m).le).subgroup c.group

theorem reduced_short (z : List c.group) : ((frame c).domain.reduce z).length ≤ m ^ 2 :=
  ((frame c).domain.reduce_bound _).trans (Nat.pow_le_pow_left (Fintype.card_fin m).le _)

namespace Piece

variable {c} (P : Piece c)

def factor : Factor m c.denominator P.group where
  lower := (frame c).domain.reduce c.relations
  upper := (frame c).domain.reduce P.gens
  low := ((frame c).domain.reduce_eq _).trans c.denominator_generated
  high := ((frame c).domain.reduce_eq _).trans P.generated
  lower_length := reduced_short c _
  upper_length := reduced_short c _
  chief := P.chief

/-- The factor algorithm does not inspect the points below the parent.
A singleton action therefore suffices for the stand-alone calculation. -/
def job : Joint.Section m m c.group where
  base := numbered c
  length := reduced_short c _
  n := 1
  B := c.denominator
  U := P.group
  factor := P.factor
  nonabelian := P.nonabelian
  source := RightAction.ofPerm 1
  kernel := by rw [RightAction.toPerm_ofPerm]; exact fun _ _ => rfl
  a := ⟨0,(P.factor.orbits (RightAction.ofPerm (1 : c.group →* Perm 1))).count_pos le_rfl⟩

end Piece

end GI.LogSquared.QuotientChief
end
