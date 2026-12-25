module

public import GIReduce.LogSquared.Coordinates.BlockPerm
public import GIReduce.LogSquared.Coordinates.StationaryStep

@[expose] public section

/-!
# Stationary block readings for alternating and whole positions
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

abbrev LightGroup (x : R.Light) :=
  ↥(Atoms.formal (R.sets x.val.val x.property) (ambient x.val.val x.property))

def lightFix (x : R.Light) : R.atBlock c main O (.inl x) →* SlotOrbit.Fix R.perm x.val.val :=
  ((R.here c main O).subtype.comp (R.atBlock c main O (.inl x)).subtype).codRestrict _
    fun g => (SlotOrbit.mem_fix _ _ _).mpr (R.stationary_block c main O (.inl x) g)

def lightRead (x : R.Light) : R.atBlock c main O (.inl x) →* R.LightGroup x :=
  (R.read x.val.val x.property).comp (R.lightFix c main O x)

abbrev WholeGroup (x : Whole C c main O) :=
  ↥(localLimit C O (localKind C c main O x))

def wholeRead (x : Whole C c main O) :
    R.atBlock c main O (.inr x) →* WholeGroup c main O x :=
  TransitionIndex.stationary (wholeMotion C c main O) (localLimit C O)
    ((R.incl c main O).comp (R.atBlock c main O (.inr x)).subtype) x
    (fun g => Subtype.ext (R.stationary_block c main O (.inr x) g))
    (fun g => R.admissible c main O g.val _ x rfl)

abbrev Local : R.Blocks c main O → Type :=
  Sum.elim R.LightGroup (WholeGroup c main O)

instance localInstance (x : R.Blocks c main O) : Group (R.Local c main O x) :=
  match x with
  | .inl i => inferInstanceAs (Group (R.LightGroup i))
  | .inr i => inferInstanceAs (Group (WholeGroup c main O i))

def localRead (x : R.Blocks c main O) :
    R.atBlock c main O x →* R.Local c main O x :=
  match x with
  | .inl i => R.lightRead c main O i
  | .inr i => R.wholeRead c main O i

end Row

end Native
end

end GI.LogSquared.Coordinates

