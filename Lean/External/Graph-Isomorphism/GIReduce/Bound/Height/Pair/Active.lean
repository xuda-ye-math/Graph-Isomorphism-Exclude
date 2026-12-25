module

public import GIReduce.Bound.Height.Pair.Request

@[expose] public section

/-!
# Removing empty slots before taking two copies

A frame may have one more slot than points. Duplicating both
lists would lose this bound. Restricting the slot action to the
image of the owner map removes only trivial projections.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)

def occupied := Finset.univ.image F.owner

theorem occupied_iff (a : Fin F.m) : a ∈ F.occupied ↔ ∃ y, F.owner y = a := by
  simp [occupied]

theorem occupied_count : F.occupied.card ≤ j.degree :=
  Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin])

def position (y : Fin j.degree) : F.occupied :=
  ⟨F.owner y,(F.occupied_iff _).mpr ⟨y,rfl⟩⟩

theorem position_onto : Function.Surjective F.position := by
  intro i
  obtain ⟨y,hy⟩ := (F.occupied_iff i).mp i.property
  exact ⟨y,Subtype.ext hy⟩

theorem occupied_action (g : j.cover.group) (a : Fin F.m) :
    F.slots g a ∈ F.occupied ↔ a ∈ F.occupied := by
  rw [F.occupied_iff,F.occupied_iff]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := g.val.surjective y
    exact ⟨x,(F.slots g).injective ((F.equivariant g x).symm.trans hy)⟩
  rintro ⟨y,rfl⟩
  exact ⟨_,F.equivariant g y⟩

def occupiedSlots : j.cover.group →* Equiv.Perm F.occupied where
  toFun g := (F.slots g).subtypePerm (F.occupied_action g)
  map_one' := by
    refine Equiv.ext (fun i => Subtype.ext ?_)
    exact congrArg (fun p : Equiv.Perm _ => p i.val) F.slots.map_one
  map_mul' g h := by
    refine Equiv.ext (fun i => Subtype.ext ?_)
    exact congrArg (fun p : Equiv.Perm _ => p i.val) (F.slots.map_mul g h)

theorem position_eq (g : j.cover.group) (x : Fin j.degree) :
    F.position (g.val x) = F.occupiedSlots g (F.position x) :=
  Subtype.ext (F.equivariant g x)

theorem occupied_trivial : F.kernel ≤ F.occupiedSlots.ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  refine Equiv.ext (fun i => Subtype.ext ?_)
  exact congrArg (fun p : Equiv.Perm _ => p i.val) (MonoidHom.mem_ker.mp (F.trivial hx))

theorem occupied_separate (B : Slice j.base) (h : F.Bundled B) (k : F.kernel) :
    (∀ i : F.occupied, F.descended B h i k = 1) ↔ B.cover.project k.val = 1 := by
  rw [← F.descended_separate B h]
  refine ⟨fun ht a => ?_,fun ht i => ht i⟩
  by_cases ha : a ∈ F.occupied
  · exact ht ⟨a,ha⟩
  have ht := F.pointwise a k (fun x hx => (ha ((F.occupied_iff a).mpr ⟨x,hx⟩)).elim)
  exact (congrArg (lower B h.full) ht).trans (map_one _)

end GI.Faithful.Ordinary.Frame

