module

public import GITheory.Table.Fixed.Pull
public import GIReduce.Table.Fixed.Provider

@[expose] public section

/-!
# Computing full preimages of the chief-series endpoints

The kernel generators and all requested preimages are obtained by
stabilizer chains on the disjoint union of the two permutation domains.
Recompression always uses the original faithful degree.
-/

namespace GI.Tables.Fixed

open GI.Faithful

variable {H P : Type} [Group H] [Group P] {d s b : ℕ}

structure Projection (d s b : ℕ) (H P : Type) [Group H] [Group P] where
  base : Numbered d s H
  degree : base.gens.length ≤ s ^ 2
  target : P →* Equiv.Perm (Fin b)
  faithful : Function.Injective target
  project : H →* P
  onto : Function.Surjective project

namespace Projection

variable (D : Projection d s b H P)

def kernel := Lifts.kernelList D.base.action D.target D.project D.base.gens

def lift := Lifts.preimage D.base.action D.target D.project D.base.gens

theorem kernel_exact : listGroup D.kernel = D.project.ker := by
  rw [kernel, Lifts.kernelList_spec _ _ D.base.injective D.faithful,
    D.base.generated, top_inf_eq]

theorem kernel_length : D.kernel.length ≤ s ^ 2 + (b + s) * (s + b) :=
  le_trans (Lifts.kernelList_length D.base.action D.target D.base.injective D.project D.base.gens)
    (Nat.add_le_add_right D.degree _)

theorem lift_exact (y : P) : D.project (D.lift y) = y := by
  apply (Lifts.preimage_spec D.base.action D.target D.base.injective D.faithful D.project
    D.base.gens y _).2
  rw [D.base.generated, Subgroup.map_top_of_surjective _ D.onto]
  exact Subgroup.mem_top _

def full (l : List P) := l.map D.lift ++ D.kernel

theorem full_length (l : List P) (hl : l.length ≤ b ^ 2) :
    (D.full l).length ≤ b ^ 2 + (s ^ 2 + (b + s) * (s + b)) := by
  rw [full, List.length_append, List.length_map]
  exact Nat.add_le_add hl D.kernel_length

theorem full_exact (l : List P) : listGroup (D.full l) = (listGroup l).comap D.project := by
  have he : (l.map D.lift).map D.project = l := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun y _ => D.lift_exact y).trans (List.map_id _)
  rw [full, listGroup_append, D.kernel_exact, ← Subgroup.comap_map_eq, ← listGroup_map, he]

def generators (l : List P) := Fibers.compress D.base (D.full l)

theorem generators_exact (l : List P) :
    listGroup (D.generators l) = (listGroup l).comap D.project :=
  (Fibers.compress_exact _ _).trans (D.full_exact l)

def factor {B U : Subgroup P} [B.Normal] [U.Normal] (A : Factor b B U) :
    Factor s (B.comap D.project) (U.comap D.project) where
  lower := D.generators A.lower
  upper := D.generators A.upper
  low := (D.generators_exact _).trans (congrArg (Subgroup.comap D.project) A.low)
  high := (D.generators_exact _).trans (congrArg (Subgroup.comap D.project) A.high)
  lower_length := Fibers.compress_length _ _
  upper_length := Fibers.compress_length _ _
  chief := Pull.chief D.project D.onto A.chief

end Projection

end GI.Tables.Fixed
