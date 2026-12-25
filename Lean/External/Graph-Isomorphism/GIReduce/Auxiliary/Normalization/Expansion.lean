module

public import GIReduce.Auxiliary.Normalization.Path

@[expose] public section

/-!
# Expansion in the original coordinates

The new cosets cover the old one exactly. Shorten the common
generator list once before copying representatives into the children.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

variable (D : Data π) {K : Subgroup G} {m : ℕ} {L : Subgroup K}

namespace Packet

def paths (q : Packet L m) (f : Frame π s)
    (he : L.map K.subtype = f.K) (z : G) : List (Path π s) :=
  let y := Path.make D f (q.gens.map K.subtype) (by rw [listGroup_map,q.top,he]) z
  q.tails.map fun t => { y with z := t.val*z }

variable (q : Packet L m) (he : L.map K.subtype = f.K) (z : G)

theorem length : (q.paths D f he z).length = q.tails.length := by simp [paths]

theorem common (y : Path π s) (hy : y ∈ q.paths D f he z) : y.frame = f := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  rfl

theorem cover (g : G) :
    (∃ y ∈ q.paths D f he z, g ∈ RightSet y.frame.K y.z) ↔ g ∈ RightSet K z := by
  constructor
  · rintro ⟨y,hy,hg⟩
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    change g*(t.val*z)⁻¹ ∈ f.K at hg
    rw [← he,mul_inv_rev,← mul_assoc] at hg
    have h := K.mul_mem (Subgroup.map_subtype_le L hg) t.property
    simpa [mem_rightSet] using h
  · intro hg
    let b : K := ⟨g*z⁻¹,hg⟩
    obtain ⟨t,ht,hb⟩ := q.covers b
    refine ⟨_,List.mem_map_of_mem ht,?_⟩
    change g*(t.val*z)⁻¹ ∈ f.K
    rw [← he,mul_inv_rev,← mul_assoc]
    exact ⟨b*t⁻¹,hb,rfl⟩

end Packet

namespace Witness

variable (x : Path π s) (b : Witness x.frame)

def capacity := 2^(x.frame.budget - b.next.budget)

omit [DecidableEq G] [Fintype X] in
theorem fits : b.next.K.relIndex x.frame.K ≤ b.capacity x := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos b.next.budget)
  rw [capacity,← pow_add,Nat.sub_add_cancel b.strict.le]
  exact b.charge

def partition : Packet (b.next.K.subgroupOf x.frame.K) x.localList.length :=
  let : Finite G := D.finite
  Packet.build _ b.test b.correct x.localList x.local_top _ (b.fits x)

def expand := (b.partition D x).paths D b.next (Subgroup.map_subgroupOf_eq_of_le b.sub) x.z

theorem common (y : Path π s) (hy : y ∈ b.expand D x) : y.frame = b.next :=
  Packet.common _ _ _ _ _ hy

theorem count : (b.expand D x).length ≤ b.next.K.relIndex x.frame.K := by
  rw [expand,Packet.length]
  exact (b.partition D x).count

theorem cover (g : G) : (∃ y ∈ b.expand D x, g ∈ RightSet y.frame.K y.z) ↔
    g ∈ RightSet x.frame.K x.z :=
  Packet.cover _ _ _ _ g

end Witness

end GI.Auxiliary.Normalization
