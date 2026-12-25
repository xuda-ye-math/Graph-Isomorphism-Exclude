module

public import GITheory.Position.Batches.Mixed.Restriction
public import GITheory.Group.Primitive.Restriction

@[expose] public section

/-!
# Permutation action on regions

Regions are actual finite subsets of the letters. The same action
transports blocks of a primitive partition and nodes of a retained forest.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} {g h : Perm X} {s t : Finset X} {x : X}

def regions (X : Type*) : Perm X →* Perm (Finset X) where
  toFun g :=
    { toFun := fun s => s.map g.toEmbedding
      invFun := fun s => s.map g.symm.toEmbedding
      left_inv := by intro s; ext; simp
      right_inv := by intro s; ext; simp }
  map_one' := by ext; simp; rfl
  map_mul' g h := by ext; simp; rfl

@[simp] theorem mem_move : x ∈ regions X g s ↔ g.symm x ∈ s := by
  simp [regions]

@[simp] theorem move_mem : g x ∈ regions X g s ↔ x ∈ s := by simp

@[simp] theorem move_card (g : Perm X) (s : Finset X) :
    (regions X g s).card = s.card := Finset.card_map _

@[simp] theorem move_subset (g : Perm X) : regions X g s ⊆ regions X g t ↔ s ⊆ t := by
  exact Finset.map_subset_map

theorem move_eq : regions X g s = s ↔ Stable g s := by
  constructor
  · intro h y
    have := move_mem (g := g) (s := s) (x := y)
    rwa [h] at this
  intro h
  ext y
  exact mem_move.trans (h.inv y)

theorem move_eq_of_mem (h : ∀ x ∈ s, g x ∈ s) : regions X g s = s := by
  apply Finset.eq_of_subset_of_card_le _ (move_card g s).ge
  intro y hy
  simpa using h _ (mem_move.mp hy)

theorem carry {b : Finset (Finset X)}
    (hb : ∀ u ∈ b, regions X g u ∈ b) : Stable (regions X g) b :=
  move_eq.mp (move_eq_of_mem hb)

variable {G : Type*} [Group G]

def induced (a : G →* Perm X) (b : Finset (Finset X))
    (h : ∀ g, ∀ u ∈ b, regions X (a g) u ∈ b) : G →* Perm b :=
  restrictPerm ((regions X).comp a) b fun g => carry (h g)

@[simp] theorem induced_apply (a : G →* Perm X) (b : Finset (Finset X))
    (h : ∀ g, ∀ u ∈ b, regions X (a g) u ∈ b) (g : G) (u : b) :
    (induced a b h g u).val = regions X (a g) u.val := rfl

theorem induced_ker (a : G →* Perm X) (b : Finset (Finset X))
    (h : ∀ g, ∀ u ∈ b, regions X (a g) u ∈ b) (g : G) :
    g ∈ (induced a b h).ker ↔ ∀ u : b, Stable (a g) u.val := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun e u => move_eq.mp (congrArg Subtype.val (DFunLike.congr_fun e u)),
    fun he => Perm.ext fun u => Subtype.ext (move_eq.mpr (he u))⟩

end GI.Auxiliary.SingleExponential.Forest
