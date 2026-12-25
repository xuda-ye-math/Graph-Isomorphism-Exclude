module

public import GITheory.Table.Subset.Choices
public import GITheory.Table.Subset.Split

@[expose] public section

/-!
# Choosing a source half and listing possible targets

The order comes from a supplied list of all points. Neither operation
requires a choice of a linear order on the point type.
-/

namespace GI.Tables.Subset

structure Domain (X : Type*) where
  points : List X
  distinct : points.Nodup
  full : ∀ x, x ∈ points

namespace Domain

variable {X : Type*} [DecidableEq X] (d : Domain X) (I : Finset X)

def inside : List X := d.points.filter (fun x => decide (x ∈ I))

theorem mem_inside (x : X) : x ∈ d.inside I ↔ x ∈ I := by simp [inside,d.full]

theorem inside_nodup : (d.inside I).Nodup := d.distinct.filter _

theorem inside_length : (d.inside I).length = I.card := by
  rw [← List.toFinset_card_of_nodup (d.inside_nodup I)]
  exact congrArg Finset.card (Finset.ext fun x => List.mem_toFinset.trans (d.mem_inside I x))

def first (m : ℕ) := ((d.inside I).take m).toFinset

theorem first_subset (m : ℕ) : d.first I m ⊆ I := by
  intro x hx
  exact (d.mem_inside _ _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))

theorem first_card {m : ℕ} (h : m ≤ I.card) : (d.first I m).card = m := by
  have hd := (d.inside_nodup I).sublist (List.take_sublist m _)
  rw [first,List.toFinset_card_of_nodup hd,List.length_take,inside_length,min_eq_left h]

def targets (m : ℕ) :=
  (choices (d.inside I) m).filter fun s => decide (s.card = m)

theorem mem_targets {m : ℕ} {J : Finset X} :
    J ∈ d.targets I m ↔ J ⊆ I ∧ J.card = m := by
  simp only [targets,List.mem_filter,choices_iff,mem_inside,decide_eq_true_eq]
  exact ⟨fun ⟨⟨h,_⟩,e⟩ => ⟨fun _ => h _,e⟩,fun ⟨h,e⟩ => ⟨⟨fun _ hx => h hx,e.le⟩,e⟩⟩

theorem targets_length (m : ℕ) : (d.targets I m).length ≤ 2^I.card := by
  have hd := (choices_nodup (d.inside_nodup I) m).filter (fun s => decide (s.card = m))
  rw [← List.toFinset_card_of_nodup (show (d.targets I m).Nodup from hd),← Finset.card_powerset]
  exact Finset.card_le_card fun _ hx =>
    Finset.mem_powerset.mpr ((d.mem_targets _).mp (List.mem_toFinset.mp hx)).1

def single (I : Finset X) (h : I.card = 1) : X :=
  I.choose (fun _ => True) (by simpa using (I.singleton_iff_unique_mem.mp (Finset.card_eq_one.mp h)))

omit [DecidableEq X] in
theorem single_eq (h : I.card = 1) : I = {single I h} := by
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
  have hx : single {x} h ∈ ({x} : Finset X) := Finset.choose_mem _ _ _
  rw [Finset.mem_singleton.mp hx]

end Domain
end GI.Tables.Subset
