module

public import GIReduce.Auxiliary.SingleExponential.Recursion.Frame

@[expose] public section

/-!
# Every right translate at a charged split

A membership test for the next subgroup drives the bounded Schreier
search. The returned lifts are multiplied on the left of the current
tail. Reusing the same compressed subgroup in each child preserves the
given forest with its smaller budget.
-/

namespace GI.Auxiliary.SingleExponential.Recursion

open Normalization GI.FiniteAlgebra.Transport

variable {C : ℕ} {B : History C} {q : Instance} {x : Frame B q}

structure Split (x : Frame B q) where
  L : Subgroup q.G
  proper : L < x.K
  forest : B.State q
  valid : B.valid q L forest
  charge : L.relIndex x.K * 2 ^ B.bank q L forest ≤ 2 ^ B.bank q x.K x.forest
  test : x.K → Bool
  mem : ∀ g, test g = true ↔ g.val ∈ L

namespace Split

variable (b : Split x)

theorem index : b.L.relIndex x.K ≤ 2 ^ (C * q.degree) :=
  (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (b.charge.trans
    (Nat.pow_le_pow_right (by decide) (B.bound q x.K x.forest x.valid)))

def partition : Packet (b.L.subgroupOf x.K) x.localList.length :=
  let : Finite q.G := q.D.finite
  Packet.build _ b.test b.mem x.localList x.local_top _ b.index

def seed : Frame B q :=
  Frame.make _ (b.partition.gens.map x.K.subtype)
    (by rw [listGroup_map, b.partition.top, Subgroup.map_subgroupOf_eq_of_le b.proper.le])
    x.z b.forest b.valid

def expand : List (Frame B q) := b.partition.tails.map fun r =>
  { b.seed with z := r.val * x.z }

theorem count : b.expand.length ≤ b.L.relIndex x.K := by
  rw [expand, List.length_map]
  exact b.partition.count

theorem cover (g : q.G) :
    (∃ y ∈ b.expand, g ∈ RightSet y.K y.z) ↔ g ∈ RightSet x.K x.z := by
  constructor
  · rintro ⟨y,hy,hg⟩
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    change g * (t.val*x.z)⁻¹ ∈ b.L at hg
    rw [mul_inv_rev, ← mul_assoc] at hg
    have h := x.K.mul_mem (b.proper.le hg) t.property
    simpa [mem_rightSet] using h
  · intro hg
    let u : x.K := ⟨g*x.z⁻¹,hg⟩
    obtain ⟨t,ht,hu⟩ := b.partition.covers u
    refine ⟨_,List.mem_map_of_mem ht,?_⟩
    change g * (t.val*x.z)⁻¹ ∈ b.L
    rw [mul_inv_rev, ← mul_assoc]
    exact hu

theorem union : (⋃ y ∈ b.expand, y.solutions) = x.solutions := by
  ext g
  simp only [Set.mem_iUnion,Frame.solutions,Instance.target,Set.mem_inter_iff]
  rw [← b.cover g]
  exact ⟨fun ⟨y,hy,ht,hg⟩ => ⟨ht,y,hy,hg⟩,fun ⟨ht,y,hy,hg⟩ => ⟨y,hy,ht,hg⟩⟩

theorem pay (c : ℕ) {y : Frame B q} (hy : y ∈ b.expand) :
    4 * b.expand.length * y.size.weight c ≤ x.size.weight c := by
  have : Finite q.G := q.D.finite
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
  exact x.size.split c _ rfl le_rfl (Size.mass_lt b.proper)
    ((Nat.mul_le_mul_right _ b.count).trans b.charge)

theorem smaller (c : ℕ) {y : Frame B q} (hy : y ∈ b.expand) :
    y.size.weight c < x.size.weight c := by
  have hp : 1 ≤ b.expand.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hy)
  have hh := b.pay c hy
  have h := Nat.mul_le_mul_right (y.size.weight c) (show 4 ≤ 4 * b.expand.length by omega)
  have := y.size.positive_weight c
  omega

end Split
end GI.Auxiliary.SingleExponential.Recursion
