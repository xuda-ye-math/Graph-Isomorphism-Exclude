module

public import GIReduce.LogSquared.Coordinates.NativeScan

@[expose] public section

/-!
# Action of the restricted subgroup on the moving positions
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

def lightPerm : R.group →* Perm R.Light where
  toFun g := (R.split.moving g).subtypePerm (fun x => stable C x.val g.val)
  map_one' := Perm.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one R.split.moving) x.val)
  map_mul' g h := Perm.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (map_mul R.split.moving g h) x.val)

abbrev here := R.limit c main O
abbrev incl := R.group.subtype.comp (R.here c main O).subtype

def intoBranch : R.here c main O →* R.branch :=
  Subgroup.inclusion fun g hg => ((R.limit_mem c main O g).mp hg).choose

theorem admissible (g : R.here c main O) :
    R.intoBranch c main O g ∈ R.afterAtoms c main O :=
  ((R.limit_mem c main O g.val).mp g.property).choose_spec

abbrev blockPerm : R.here c main O →* Perm (R.Blocks c main O) :=
  (Perm.sumCongrHom _ _).comp
    ((R.lightPerm.comp (R.here c main O).subtype).prod
      ((keptPerm C c main O).comp (R.incl c main O)))

theorem underlying_perm (g : R.here c main O) (x : R.Blocks c main O) :
    R.underlying c main O (R.blockPerm c main O g x) =
      R.perm g.val (R.underlying c main O x) := by
  cases x <;> rfl

theorem width_perm (g : R.here c main O) (x : R.Blocks c main O) :
    R.weight c main O (.inl (R.blockPerm c main O g x)) =
      R.weight c main O (.inl x) := by
  cases x with
  | inl i => exact congrArg (· + 2) (R.stable_size g.val _ i.property)
  | inr i => exact congrArg (localWeight C O) (O.kind_stable g.val.val i.val)

abbrev atBlock (x : R.Blocks c main O) := SlotOrbit.Fix (R.blockPerm c main O) x

theorem stationary_block (x : R.Blocks c main O) (g : R.atBlock c main O x) :
    R.perm g.val.val (R.underlying c main O x) = R.underlying c main O x := by
  rw [← R.underlying_perm, (SlotOrbit.mem_fix _ _ _).mp g.property]
end Row

end Native
end

end GI.LogSquared.Coordinates

