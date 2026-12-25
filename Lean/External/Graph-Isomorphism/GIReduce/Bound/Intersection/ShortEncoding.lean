module

public import GIReduce.Bound.Intersection.Encoding
public import GITheory.Bound.Intersection.Short

@[expose] public section

/-!
# Encoding the two projections of a short request

Each row contains the local permutations in block order followed by its
outer permutation. The two packets use identical generator order so that
the reader can reconstruct the original pairs without a matching step.
The top packet contains the denominator and the cyclic subgroup lifts.
-/

namespace GI.Faithful

abbrev Row (s q : ℕ) := (Fin q → Perm s) × Perm q
abbrev Rows (s q : ℕ) := List (Row s q) × Row s q

structure Packet where
  degree : ℕ
  blocks : ℕ
  groups : List (Perm degree) × List (Perm degree) × List (Perm degree)
  cosets : Rows degree blocks × Rows degree blocks

namespace Packet

def rowCodec (s q : ℕ) : Codec (Row s q) :=
  ((Codec.permutation s).vector q).pair (Codec.permutation q)

def rowsCodec (s q : ℕ) : Codec (Rows s q) :=
  let c := rowCodec s q
  c.list.pair c

def groupsCodec (s : ℕ) :=
  let c := (Codec.permutation s).list
  c.pair (c.pair c)

def bodyCodec (s q : ℕ) :=
  let c := rowsCodec s q
  (groupsCodec s).pair (c.pair c)

variable (p : Packet)

def encode : Bits :=
  Codec.nat.put p.degree ++ (Codec.nat.put p.blocks ++
    (bodyCodec p.degree p.blocks).put (p.groups, p.cosets))

def read (b : Bits) : Option (Packet × Bits) := do
  let (s, t) ← Codec.nat.read b
  let (q, u) ← Codec.nat.read t
  let ((g, c), r) ← (bodyCodec s q).read u
  return (⟨s, q, g, c⟩, r)

@[simp] theorem read_encode (t : Bits) : read (p.encode ++ t) = some (p, t) := by
  simp [read, encode, List.append_assoc]

theorem header : p.degree + p.blocks + 2 ≤ p.encode.length := by
  simp only [encode, List.length_append, Codec.nat_length]
  omega

theorem lists : p.cosets.1.1.length + p.cosets.2.1.length ≤ p.encode.length := by
  simp only [encode, List.length_append, bodyCodec, rowsCodec, Codec.pair, Codec.list,
    Codec.nat_length]
  omega

variable {s q : ℕ} {A : Subgroup (Perm s)}

def row (x : Wreath A (Fin q)) : Row s q := (fun i => (x.base i).val, x.outer)

theorem row_injective : Function.Injective (row (q := q) (A := A)) := by
  intro x y h
  exact Wreath.ext (funext fun i => Subtype.ext (congrFun (congrArg Prod.fst h) i))
    (congrArg Prod.snd h)

def rows (a : GeneratorCoset (Wreath A (Fin q))) : Rows s q :=
  (a.generators.map row, row a.rep)

end Packet

namespace TopQuestion

variable {d : ℕ} (t : TopQuestion d)

def packet : Packet where
  degree := t.J.degree
  blocks := t.q
  groups := (t.J.cover.generators.map t.J.cover.group.subtype,
    t.J.cover.relations.map t.J.cover.group.subtype,
    t.J.cyclicLifts.map t.J.cover.group.subtype)
  cosets := (Packet.rows t.left, Packet.rows t.right)

def measure : ℕ := 16 + t.packet.encode.length

theorem min_measure : 16 ≤ t.measure := Nat.le_add_right _ _

theorem lists_le : t.left.generators.length + t.right.generators.length ≤ t.measure := by
  apply le_trans _ (Nat.le_add_left _ _)
  simpa only [packet, Packet.rows, List.length_map] using t.packet.lists

theorem degree_le : t.J.degree + t.q + 2 ≤ t.measure :=
  le_trans t.packet.header (Nat.le_add_left _ _)

end TopQuestion

namespace Short

variable {d : ℕ} (r : Short d)

def localPacket : Packet where
  degree := r.B.degree
  blocks := r.q
  groups := (r.B.gens.map r.B.group.subtype, [], [])
  cosets := (Packet.rows (r.left.project r.second), Packet.rows (r.right.project r.second))

def encode : Bits := r.topQuestion.packet.encode ++ r.localPacket.encode

def read (b : Bits) : Option (Packet × Packet) := do
  let (u, v) ← Packet.read b
  let (w, rest) ← Packet.read v
  if rest.isEmpty then some (u, w) else none

theorem read_encode : read r.encode = some (r.topQuestion.packet, r.localPacket) := by
  have he := r.localPacket.read_encode []
  rw [List.append_nil] at he
  simp [read, encode, he]

def measure : ℕ := 16 + r.encode.length

theorem top_le : r.topQuestion.measure ≤ r.measure := by
  rw [measure, encode, List.length_append]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem local_le : r.B.degree + r.q + 2 ≤ r.measure := by
  rw [measure, encode, List.length_append]
  exact le_trans r.localPacket.header (le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))

theorem min_measure : 16 ≤ r.measure := Nat.le_add_right _ _

theorem square_le : r.squareDegree + 2 ≤ r.measure ^ 3 := by
  have hn := r.min_measure
  have hl := r.local_le
  have hsq := Nat.mul_le_mul (show r.q ≤ r.measure by omega)
    (show r.B.degree + 1 ≤ r.measure by omega)
  have hm := Nat.mul_le_mul_left (r.measure * r.measure) hn
  have hu := Nat.mul_le_mul_right r.measure hn
  rw [squareDegree_eq, Nat.mul_assoc, Nat.pow_succ, Nat.pow_two]
  omega

end Short

end GI.Faithful
