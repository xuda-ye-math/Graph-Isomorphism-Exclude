module

public import GIReduce.Bound.Ordinary.TopPrincipal.Request
public import GIModel.Codec

@[expose] public section

/-!
# Encoding the variable part of a homogeneous request

The restricted frame and packing are shared by the entire batch.
An individual request needs only the two vectors. The separating
linear forms already stored in that frame give an injective binary
encoding without enumerating the vector space.
-/

namespace GI.Vector.Affine.Frame.VectorPair

variable {p d s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

def record (N : Frame.{0,0} p P d) (x : N.V) : List ℕ :=
  N.coords.tests.map fun t => (t x).val

theorem record_injective (N : Frame.{0,0} p P d) : Function.Injective (record N) := by
  intro x y he
  apply sub_eq_zero.mp
  apply N.coords.separates
  intro t ht
  rw [map_sub,sub_eq_zero]
  exact ZMod.val_injective p (List.map_inj_left.mp he t ht)

def packet (q : N.VectorPair) : Bits :=
  (Codec.nat.list.pair Codec.nat.list).put (record N q.source,record N q.target)

theorem packet_injective (N : Frame.{0,0} p P d) :
    Function.Injective (packet (N := N)) := by
  rintro ⟨x,y,hx,hy⟩ ⟨v,w,hv,hw⟩ he
  have h := (Codec.nat.list.pair Codec.nat.list).injective he
  obtain rfl := record_injective N (congrArg Prod.fst h)
  obtain rfl := record_injective N (congrArg Prod.snd h)
  rfl

def packetLimit (d s : ℕ) := 2 * (s^6 + 1 + s^6 * d)

theorem record_size (h : N.Bounds s) (x : N.V) :
    (Codec.nat.list.put (record N x)).length ≤ s^6 + 1 + s^6 * d := by
  have ht : (record N x).length ≤ s^6 := by
    rw [record,List.length_map]
    exact (le_max_right _ _).trans h.width
  refine (Codec.nat.list_length_le _ d ?_).trans
    (Nat.add_le_add (Nat.succ_le_succ ht) (Nat.mul_le_mul_right _ ht))
  intro n hn
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hn
  rw [Codec.nat_length]
  exact (ZMod.val_lt (t x)).trans_le h.characteristic

theorem packet_size (h : N.Bounds s) (q : N.VectorPair) :
    q.packet.length ≤ packetLimit d s := by
  rw [packet,Codec.pair,List.length_append,packetLimit,two_mul]
  exact Nat.add_le_add (record_size h _) (record_size h _)

end GI.Vector.Affine.Frame.VectorPair
