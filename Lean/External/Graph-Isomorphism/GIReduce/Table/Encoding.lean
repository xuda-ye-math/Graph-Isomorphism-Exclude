module

public import GIReduce.Table.Entries

@[expose] public section

/-!
# The numbered compatible-table input

A generator has two columns, one on the faithful domain and one on rows.
Each table cell is an optional coset on the first domain. Empty row sets
are allowed. The complete encoded matrix is part of the input measure.
-/

namespace GI.Tables

open GI.Faithful

abbrev Columns (s n : ℕ) := List (Perm s × Perm n)
abbrev Matrix (s n : ℕ) := Fin n → Fin n → Option (GeneratorCoset (Perm s))

structure Packet where
  degree : ℕ
  rows : ℕ
  body : Columns degree rows × Matrix degree rows

namespace Packet

def columnCodec (s n : ℕ) := (Codec.permutation s).pair (Codec.permutation n)

def matrixCodec (s n : ℕ) := (((Payload.cosetCodec s).option.vector n).vector n)

def codec (s n : ℕ) := (columnCodec s n).list.pair (matrixCodec s n)

def encode (p : Packet) : Bits :=
  Codec.nat.put p.degree ++ (Codec.nat.put p.rows ++ (codec p.degree p.rows).put p.body)

def decode (b : Bits) : Option Packet := do
  let (s, t) ← Codec.nat.read b
  let (n, u) ← Codec.nat.read t
  let v ← (codec s n).decode u
  return ⟨s, n, v⟩

@[simp] theorem decode_encode (p : Packet) : decode p.encode = some p := by
  simp [decode, encode]

theorem encode_injective : Function.Injective encode :=
  fun _ _ h => Option.some.inj (by simpa only [decode_encode] using congrArg decode h)

end Packet

namespace Input

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G) (t : Input G)

def packet : Packet where
  degree := s
  rows := t.rows
  body := (R.gens.map (R.action.prod t.action.toPerm),
    fun i j => (t.cell i j).map (GeneratorCoset.project R.action))

def measure : ℕ := 16 + (t.packet R).encode.length

theorem min_measure : 16 ≤ t.measure R := Nat.le_add_right _ _

theorem header : s + t.rows + 2 ≤ t.measure R := by
  simp only [measure, Packet.encode, packet, List.length_append, Codec.nat_length]
  omega

theorem gens_le : R.gens.length ≤ t.measure R := by
  simp only [measure, Packet.encode, packet, Packet.codec, Codec.pair, Codec.list,
    List.length_append, Codec.nat_length, List.length_map]
  omega

theorem visible_cell (i j : Fin t.rows) :
    (GeneratorCoset.interpret ((t.packet R).body.2 i j)).solutions =
      R.action '' entries t.cell i j :=
  projected_solutions R.action _

end Input

namespace Size

variable {N k m x y : ℕ}

theorem up (hN : 2 ≤ N) (h : x ≤ N ^ k) (he : k ≤ m) : x ≤ N ^ m :=
  le_trans h (Nat.pow_le_pow_right (by omega) he)

theorem add (hN : 2 ≤ N) (hx : x ≤ N ^ k) (hy : y ≤ N ^ k) :
    x + y ≤ N ^ (k + 1) := by
  apply le_trans (Nat.add_le_add hx hy)
  rw [← Nat.mul_two, Nat.pow_succ]
  exact Nat.mul_le_mul_left _ hN

theorem plus (hN : 2 ≤ N) (hx : x ≤ N ^ k) (hy : y ≤ N ^ m) :
    x + y ≤ N ^ (max k m + 1) :=
  add hN (up hN hx (le_max_left _ _)) (up hN hy (le_max_right _ _))

theorem mul (hx : x ≤ N ^ k) (hy : y ≤ N ^ m) : x * y ≤ N ^ (k + m) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hx hy

theorem one (h : x ≤ N) : x ≤ N ^ 1 := by simpa

theorem header (hN : 2 ≤ N) (hx : x ≤ N ^ k) {a : ℕ} (ha : 1 ≤ a) (hy : y ≤ N ^ a) :
    x + 1 + x * y ≤ N ^ (k + a + 1) := by
  apply add hN _ (mul hx hy)
  exact up hN (add hN hx (Nat.one_le_pow _ _ (by omega))) (by omega)

theorem list {α : Type} (c : Codec α) (l : List α) (hN : 2 ≤ N)
    (hl : l.length ≤ N ^ k) (hm : 1 ≤ m) (he : ∀ a ∈ l, (c.put a).length ≤ N ^ m) :
    (c.list.put l).length ≤ N ^ (k + m + 1) :=
  le_trans (c.list_length_le _ _ he) (header hN hl hm le_rfl)

theorem vector {α : Type} (c : Codec α) {n : ℕ} (f : Fin n → α)
    (hN : 2 ≤ N) (hn : n ≤ N) (hm : 1 ≤ m) (he : ∀ i, (c.put (f i)).length ≤ N ^ m) :
    ((c.vector n).put f).length ≤ N ^ (m + 2) := by
  rw [show m + 2 = 1 + m + 1 by omega]
  exact le_trans (c.vector_length_le _ _ he) (header hN (one hn) hm le_rfl)

theorem permutation {s : ℕ} (hs : s + 1 ≤ N) (g : Perm s) :
    ((Codec.permutation s).put g).length ≤ N ^ 2 := by
  apply le_trans (Codec.permutation_length_le _)
  rw [Nat.pow_two]
  have he := Nat.mul_le_mul hs hs
  rw [Nat.succ_mul] at he
  omega

end Size

end GI.Tables
