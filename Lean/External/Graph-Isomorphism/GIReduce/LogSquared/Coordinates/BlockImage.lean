module

public import GIReduce.LogSquared.Coordinates.BlockRead
public import GIReduce.LogSquared.Coordinates.OrbitTable

@[expose] public section

/-!
# The actual image on the mixed positions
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

abbrev atom (b : Atoms.Key R.labels) :
    R.here c main O →* alternatingGroup (Atoms.LetterType R.labels b) where
  toFun g := R.factors (R.intoBranch c main O g) b.1 b.2
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' g h := by rw [map_mul,map_mul]; rfl

instance blockEq : DecidableEq (R.Blocks c main O) :=
  (R.underlying c main O).injective.decidableEq

variable (D : SlotOrbit (R.blockPerm c main O))

abbrev mixedTable := OrbitTable.table D (R.Local c main O) R.labels
abbrev onBlocks := OrbitTable.shift D (R.Local c main O) R.labels (R.localRead c main O)

variable [Fintype (Whole C c main O)]

def sumEq (A B : Type) [DecidableEq A] [DecidableEq B] :
    DecidableEq (A ⊕ B) := inferInstance

instance mixedEq : DecidableEq (R.Blocks c main O ⊕ (Σ b, Atoms.LetterType R.labels b)) :=
  sumEq (R.Blocks c main O) (Σ b, Atoms.LetterType R.labels b)

instance kindEq : DecidableEq (D.Rep ⊕ Atoms.Key R.labels) :=
  sumEq D.Rep (Atoms.Key R.labels)

def actual : R.here c main O →* (R.mixedTable c main O D).layout.ambient :=
  (R.onBlocks c main O D).actual (R.atom c main O)

theorem atoms_actual (g : R.here c main O) :
    Atoms.readProduct R.labels (R.mixedTable c main O D) (R.actual c main O D g) =
      R.factors (R.intoBranch c main O g) :=
  funext fun i => funext fun j =>
    (R.onBlocks c main O D).projection_actual (R.atom c main O) g ⟨i,j⟩

theorem perm_actual (g : R.here c main O) (x : R.Blocks c main O) :
    let L := R.mixedTable c main O D
    L.layout.smallPermutation (R.actual c main O D g) (L.slotEquiv.symm x) =
      L.slotEquiv.symm (R.blockPerm c main O g x) :=
  (R.onBlocks c main O D).slot_actual (R.atom c main O) g x

theorem local_actual (g : R.here c main O) (x : R.Blocks c main O) :
    let L := R.mixedTable c main O D
    L.layout.sourceBase (R.actual c main O D g) (L.slotEquiv.symm x) =
      OrbitTable.insert D (R.Local c main O) (D.kind x)
        (R.localRead c main O _ (D.transitions.step _ g x rfl)) :=
  (R.onBlocks c main O D).step_actual (R.atom c main O) g x
end Row

end Native
end

end GI.LogSquared.Coordinates

