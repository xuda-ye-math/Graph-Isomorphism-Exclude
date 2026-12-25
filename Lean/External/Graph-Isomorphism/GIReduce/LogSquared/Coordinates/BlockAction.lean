module

public import GIReduce.LogSquared.Coordinates.WholeAction

@[expose] public section

/-!
# Stationary actions on the two sorts of retained blocks
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

def fixBlock (x : R.Blocks c main O) :
    R.atBlock c main O x →* SlotOrbit.Fix R.perm (R.underlying c main O x) :=
  ((R.here c main O).subtype.comp (R.atBlock c main O x).subtype).codRestrict _
    fun g => (SlotOrbit.mem_fix _ _ _).mpr (R.stationary_block c main O x g)

def keptAction (x : Whole C c main O) :
    Normalized N.powerBase.K (WholeGroup c main O x) (R.spaceAt x.val) :=
  ((simpleSlots C).optional x.val).plainAction (R.label x.val) x.property.1
    ((copyModel C x.val O).comap (localLimit C O (O.kind x.val)).subtype)

theorem kept_factor (x : Whole C c main O) (g : R.atBlock c main O (.inr x)) :
    ∃ u : N.powerBase.Kˣ, ∀ v, R.projectAt x.val
        (R.fixedAt x.val (R.fixBlock c main O (.inr x) g) v) =
      (u : N.powerBase.K) • (R.keptAction c main O x).act (R.wholeRead c main O x g)
        (R.projectAt x.val v) :=
  ((simpleSlots C).optional x.val).plain_factor (R.label x.val) x.property.1
    ((copyModel C x.val O).comap (localLimit C O (O.kind x.val)).subtype)
    (R.wholeRead c main O x g) _
    (copy_factor C x.val O (SlotOrbit.up C.activePerm R.group x.val
      (R.fixBlock c main O (.inr x) g)))

def onBlock (x : R.Blocks c main O) :
    Normalized N.powerBase.K (R.Local c main O x) (R.spaceAt (R.underlying c main O x)) :=
  match x with
  | .inl i => R.observed i.val.val i.property
  | .inr i => R.keptAction c main O i

theorem block_factor (x : R.Blocks c main O) (g : R.atBlock c main O x) :
    ∃ u : N.powerBase.Kˣ, ∀ v, R.projectAt (R.underlying c main O x)
        (R.fixedAt _ (R.fixBlock c main O x g) v) =
      (u : N.powerBase.K) • (R.onBlock c main O x).act (R.localRead c main O x g)
        (R.projectAt _ v) := by
  cases x with
  | inl i => exact R.observed_factor _ i.property (R.lightFix c main O i g)
  | inr i => exact R.kept_factor c main O i g
end Row

end Native
end

end GI.LogSquared.Coordinates

