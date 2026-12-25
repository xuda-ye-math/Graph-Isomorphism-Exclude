module

public import GIReduce.Bound.Ordinary.TopPrincipal.Packet

@[expose] public section

/-!
# A single rectangular batch for all strict restrictions

The composite subgroup supplies every homogeneous subproblem. Its
index is bounded by the original dimension, so at most the square
of that dimension many pairs are visited, including repetitions.
-/

namespace GI.Vector.Affine.Frame.Restriction

open GI.Tables

variable {p d s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Restriction) (v u : N.V)

def pairs : List (C.Row × C.Row) :=
  List.finRange C.reps.length ×ˢ List.finRange C.reps.length

theorem covers (i j : C.Row) : (i,j) ∈ C.pairs :=
  List.mem_product.mpr ⟨List.mem_finRange i,List.mem_finRange j⟩

theorem area : C.pairs.length ≤ N.dimension ^ 2 := by
  rw [pairs,List.length_product,List.length_finRange,← sq]
  exact Nat.pow_le_pow_left C.bound _

def step (a : C.Row × C.Row) :=
  C.child.onePair (C.row v a.1) (C.row u a.2)

def batch : C.child.Homogeneous C.Grid :=
  Collect.fill C.child.reject (C.step v u) C.pairs

variable (f : C.child.VectorPair → C.child.Raw)

theorem batch_exact (hf : ∀ q ∈ (C.batch v u).requests f, q.Good (f q)) :
    C.GoodGrid v u ((C.batch v u).run f) := by
  rw [batch,Collect.requests] at hf
  intro i j
  rw [batch,Collect.at_index _ _ _ _ (C.covers i j)]
  exact C.child.onePair_exact _ _ f fun q h =>
    hf q (List.mem_flatMap.mpr ⟨(i,j),C.covers i j,h⟩)

theorem batch_bound (h : N.Bounds s) :
    Query.Within (fun q => q.packet.length) f (C.batch v u)
      ⟨0,N.dimension ^ 2,VectorPair.packetLimit d s⟩ := by
  have hm := Collect.within C.child.reject (C.step v u) f
    (size := fun q => q.packet.length) (b := ⟨0,1,VectorPair.packetLimit d s⟩)
    C.pairs (fun _ _ => ⟨(C.child.onePair_work _ _ f).le,
      C.child.onePair_count _ _ f,fun q _ => q.packet_size (C.bounds h)⟩)
  rw [mul_zero,mul_one] at hm
  exact ⟨hm.1,hm.2.1.trans C.area,hm.2.2⟩

theorem batch_packet_sum (h : N.Bounds s) :
    (((C.batch v u).requests f).map fun q => q.packet.length).sum ≤
      N.dimension ^ 2 * VectorPair.packetLimit d s := by
  obtain ⟨_,hn,hb⟩ := C.batch_bound v u f h
  exact (Query.map_sum_le _ _ _ hb).trans (Nat.mul_le_mul_right _ hn)

end GI.Vector.Affine.Frame.Restriction
