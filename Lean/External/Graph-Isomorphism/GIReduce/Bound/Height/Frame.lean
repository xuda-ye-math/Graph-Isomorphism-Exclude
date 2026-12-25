module

public import GIReduce.Bound.Height.Transport
public import GIReduce.Bound.Ordinary.Linear.Single

@[expose] public section

/-!
# The height schedule on ordinary frames

All three slices are normal subgroups on the original cover. Their
generator lists include the common denominator and each has length
at most the square of the degree. The witness slice is assembled
using the local heights, so different slots may be at different levels.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Faithful.Layer Subgroup

variable {d : ℕ} {j : Internal d} (F : Frame j)

def ambientList (S : Fin F.m → List F.kernel) :=
  (F.assemble S).map F.kernel.subtype

theorem ambient_length (S : Fin F.m → List F.kernel) :
    (F.ambientList S).length ≤ j.degree ^ 2 := by
  rw [ambientList,List.length_map]
  exact F.assemble_length _

theorem ambient_eq (S : Fin F.m → List F.kernel) (A : ∀ i, Subgroup (F.Part i))
    (hS : ∀ i, listGroup (S i) = (A i).comap (F.localMap i)) :
    listGroup (F.ambientList S) = F.bundle A := by
  rw [ambientList,listGroup_map,F.assemble_eq A S hS]
  rfl

def fixedSlice (S : Fin F.m → List F.kernel)
    (hn : (listGroup (F.ambientList S)).Normal) : Slice j.base where
  group := listGroup (F.ambientList S)
  normal := hn
  gens := F.ambientList S
  generated := rfl
  length := F.ambient_length S

noncomputable def residualSlice (k : ℕ) : Slice j.base :=
  F.fixedSlice (fun i => ((F.filtration i).level k).gens) (by
    rw [F.ambient_eq _ (fun i => residual k (F.Part i)) (fun i => F.filtration_eq i k)]
    exact F.bundle_normal _ (F.stable_residual k))

theorem residualSlice_eq (k : ℕ) :
    (F.residualSlice k).group = F.bundle (fun i => residual k (F.Part i)) :=
  F.ambient_eq _ _ (fun i => F.filtration_eq i k)

theorem localWitness_eq (i : Fin F.m) : listGroup (F.filtration i).witness.gens =
    (GI.Height.terminal (F.Part i)).comap (F.localMap i) :=
  (F.filtration i).witness.generated.trans (F.filtration i).witness_group

noncomputable def witnessSlice : Slice j.base :=
  F.fixedSlice (fun i => (F.filtration i).witness.gens) (by
    rw [F.ambient_eq _ (fun i => GI.Height.terminal (F.Part i)) F.localWitness_eq]
    exact F.bundle_normal _ F.stable_terminal)

theorem witnessSlice_eq :
    F.witnessSlice.group = F.bundle (fun i => GI.Height.terminal (F.Part i)) :=
  F.ambient_eq _ _ F.localWitness_eq

noncomputable def partSlice (b : Option Bool) : Slice j.base :=
  F.fixedSlice (fun i => F.localPart i b) (by
    rw [F.ambient_eq _ (fun i => part (F.Part i) b) (fun i => F.localPart_eq i b)]
    exact F.bundle_normal _ (F.stable_part b))

theorem partSlice_eq (b : Option Bool) :
    (F.partSlice b).group = F.bundle (fun i => part (F.Part i) b) :=
  F.ambient_eq _ _ (fun i => F.localPart_eq i b)

theorem witnessSlice_full : j.cover.denominator ≤ F.witnessSlice.group :=
  (F.bundle_full _).trans F.witnessSlice_eq.ge

theorem witnessSlice_le : F.witnessSlice.group ≤ F.kernel :=
  F.witnessSlice_eq.le.trans (F.bundle_inside _)

theorem partSlice_full (b : Option Bool) : j.cover.denominator ≤ (F.partSlice b).group :=
  (F.bundle_full _).trans (F.partSlice_eq b).ge

theorem partSlice_le (b : Option Bool) : (F.partSlice b).group ≤ F.witnessSlice.group := by
  rw [F.partSlice_eq,F.witnessSlice_eq]
  rintro _ ⟨k,hk,rfl⟩
  exact mem_map_of_mem _ ((F.family_iff _ k).mpr (fun i =>
    part_le _ b ((F.family_iff _ _).mp hk i)))

theorem witnessSlice_iff (k : F.kernel) :
    k.val ∈ F.witnessSlice.group ↔ ∀ i, F.localMap i k ∈ GI.Height.terminal (F.Part i) := by
  rw [F.witnessSlice_eq]
  exact F.bundle_iff _ k

theorem partSlice_iff (b : Option Bool) (k : F.kernel) :
    k.val ∈ (F.partSlice b).group ↔ ∀ i, F.localMap i k ∈ part (F.Part i) b := by
  rw [F.partSlice_eq]
  exact F.bundle_iff _ k

end GI.Faithful.Ordinary.Frame

