module

public import GIReduce.Bound.Ordinary.Table.Substitute
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Cyclic

@[expose] public section

/-!
# A cyclic subgroup carried through a numbered table

The input is a list of lifts. Compression is by membership
tests in the given permutation representation. No generator
of a cyclic group is chosen by an existence proof.
-/

namespace GI.Faithful.Ordinary.Frame.Mixed.Vector

open GI.Tables GI.Bound

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G}

structure Hint (R : Numbered d s G) where
  generators : List G
  normal : (listGroup generators).Normal
  cyclic : IsCyclic (listGroup generators)

namespace Hint

variable (H : Hint R)

def packed := Fibers.compress R H.generators

theorem packed_eq : listGroup H.packed = listGroup H.generators :=
  Fibers.compress_exact _ _

theorem packed_length : H.packed.length ≤ s^2 := Fibers.compress_length _ _

def encode (R : Numbered d s G) : G →* (Table.cover R).group := R.equiv.toMonoidHom

def read (R : Numbered d s G) : G →* (Table.cover R).denote :=
  (Table.cover R).project.comp R.equiv.toMonoidHom

theorem bijective (R : Numbered d s G) : Function.Bijective (read R) := by
  have hi : Function.Injective (Table.cover R).project := by
    apply (Table.cover R).project.ker_eq_bot_iff.mp
    exact (Table.cover R).ker_project
  exact ⟨hi.comp R.equiv.injective,(Table.cover R).project_surjective.comp R.equiv.surjective⟩

def lifts : List (Table.cover R).group := H.packed.map (encode R)

theorem lifts_length : H.lifts.length ≤ s^2 := by
  rw [lifts,List.length_map]
  exact H.packed_length

theorem lift_group :
    listGroup (H.lifts.map (Table.cover R).project) = (listGroup H.generators).map (read R) := by
  rw [lifts,List.map_map,show (Table.cover R).project ∘ encode R = read R from rfl,
    listGroup_map,H.packed_eq]

def top : TopBase d where
  degree := s
  cover := Table.cover R
  classBound := (Table.top R).classBound
  cyclicLifts := H.lifts
  normal := by
    rw [H.lift_group]
    exact H.normal.map _ (bijective R).2
  cyclic := by
    rw [H.lift_group]
    let _ := H.cyclic
    exact isCyclic_of_surjective _ ((read R).subgroupMap_surjective (listGroup H.generators))

noncomputable def logIndex := Nat.clog 2 (listGroup H.generators).index

theorem index : H.top.logIndex = H.logIndex := by
  change Nat.clog 2 (listGroup (H.lifts.map (Table.cover R).project)).index = _
  rw [H.lift_group,Subgroup.index_map_of_bijective (bijective R)]
  rfl

end Hint

end GI.Faithful.Ordinary.Frame.Mixed.Vector
