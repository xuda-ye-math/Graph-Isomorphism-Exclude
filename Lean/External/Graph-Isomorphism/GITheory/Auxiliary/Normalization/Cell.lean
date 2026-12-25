module

public import GITheory.Auxiliary.Normalization.Potential
public import GITheory.Group.Primitive.Order

@[expose] public section

/-!
# Active cells inside one fixed permutation representation

Every new cell starts with a pending sign test. Once its image is
known to be even, this information survives passage to subgroups.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type*} [Group G] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {K L : Subgroup G}

structure Cell (X : Type*) where
  points : Finset X
  pending : Bool
deriving DecidableEq

namespace Cell

variable (c : Cell X)

def size := c.points.card

def cost (s : ℕ) := price s c.size c.pending.toNat

def Fixed (π : G →* Perm X) (g : G) : Prop := ∀ x ∈ c.points, π g x = x

def Stable (π : G →* Perm X) (K : Subgroup G) : Prop :=
  ∀ g ∈ K, ∀ x, π g x ∈ c.points ↔ x ∈ c.points

omit [DecidableEq X] in
theorem Stable.restrict {c : Cell X} (h : c.Stable π K) (hl : L ≤ K) :
    c.Stable π L := fun g hg => h g (hl hg)

def perm (h : c.Stable π K) : K →* Perm c.points where
  toFun g := (π g.val).subtypePerm (h g.val g.property)
  map_one' := by ext x; simp
  map_mul' g k := by
    ext x
    change π (g.val * k.val) x.val = π g.val (π k.val x.val)
    rw [map_mul,Perm.mul_apply]

omit [DecidableEq X] in
theorem perm_apply (h : c.Stable π K) (g : K) (x : c.points) :
    (c.perm h g x).val = π g.val x.val := rfl

omit [DecidableEq X] in
theorem perm_one (h : c.Stable π K) (g : K) :
    c.perm h g = 1 ↔ c.Fixed π g.val := by
  refine ⟨fun he x hx => ?_,fun hf => Perm.ext fun x => Subtype.ext (hf x.val x.property)⟩
  simpa only [he,Perm.one_apply] using (c.perm_apply h g ⟨x,hx⟩).symm

structure Valid (π : G →* Perm X) (s : ℕ) (K : Subgroup G) : Prop where
  pos : 0 < c.size
  cap : c.size ≤ width s
  stable : c.Stable π K
  even : c.pending = false → (c.perm stable).range ≤ alternatingGroup c.points

theorem Valid.restrict {c : Cell X} (h : c.Valid π s K) (hl : L ≤ K) :
    c.Valid π s L where
  pos := h.pos
  cap := h.cap
  stable := h.stable.restrict hl
  even := by
    rintro hp _ ⟨g,rfl⟩
    apply h.even hp
    exact ⟨⟨g.val,hl g.property⟩,rfl⟩

omit [DecidableEq X] in
theorem pending_le : c.pending.toNat ≤ 1 := by
  cases c.pending <;> decide

omit [DecidableEq X] in
theorem cost_pos (h : 0 < c.size) (s : ℕ) : 0 < c.cost s :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (delete s _ h)

end Cell

end GI.Auxiliary.Normalization
