module

public import GITheory.Bound.Intersection.Inputs
public import GIModel.Vector
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Encoding and compression of internal intersection requests

Every list and representative is sent in the faithful permutation cover.
The encoded word contains no maps for the parent's answer pullback. All
polynomial estimates include length headers and the permutation degree.
-/

namespace GI.Faithful

abbrev Perm (s : ℕ) := Equiv.Perm (Fin s)

abbrev Body (s : ℕ) := List (Perm s) × List (Perm s) ×
  GeneratorCoset (Perm s) × GeneratorCoset (Perm s)

structure Payload where
  degree : ℕ
  data : Body degree

namespace Payload

def cosetCodec (s : ℕ) : Codec (GeneratorCoset (Perm s)) :=
  let c := Codec.permutation s
  (c.list.pair c).via (fun a => (a.generators, a.rep))
    (fun p => some ⟨p.1, p.2⟩) (by rintro ⟨_, _⟩ ⟨_, _⟩; simp)

def bodyCodec (s : ℕ) : Codec (Body s) :=
  let c := (Codec.permutation s).list
  c.pair (c.pair ((cosetCodec s).pair (cosetCodec s)))

def encode (w : Payload) : Bits :=
  Codec.nat.put w.degree ++ (bodyCodec w.degree).put w.data

def decode (b : Bits) : Option Payload := do
  let (s, t) ← Codec.nat.read b
  let data ← (bodyCodec s).decode t
  return ⟨s, data⟩

@[simp] theorem decode_encode (w : Payload) : decode w.encode = some w := by
  simp [decode, encode]

theorem encode_injective : Function.Injective encode :=
  fun _ _ h => Option.some.inj (by simpa only [decode_encode] using congrArg decode h)

/-- Solution lifts as a set of permutations, computed from the visible data. -/
def lifts (w : Payload) : Set (Perm w.degree) :=
  w.data.2.2.1.solutions ∩ w.data.2.2.2.solutions

def permBound (s : ℕ) := s + 1 + s * (s + 1)

def listBound (s : ℕ) := s ^ 2 + 1 + s ^ 2 * permBound s

theorem list_length {s : ℕ} (l : List (Perm s)) (h : l.length ≤ s ^ 2) :
    ((Codec.permutation s).list.put l).length ≤ listBound s :=
  le_trans ((Codec.permutation s).list_length_le l (permBound s)
    (fun σ _ => Codec.permutation_length_le σ))
      (Nat.add_le_add (Nat.add_le_add_right h 1) (Nat.mul_le_mul_right _ h))

theorem coset_length {s : ℕ} (a : GeneratorCoset (Perm s)) (h : a.generators.length ≤ s ^ 2) :
    ((cosetCodec s).put a).length ≤ listBound s + permBound s := by
  change (((Codec.permutation s).list.put a.generators) ++
    ((Codec.permutation s).put a.rep)).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (list_length _ h) (Codec.permutation_length_le _)

theorem polynomial (s : ℕ) :
    16 + (s + 1 + (listBound s + (listBound s +
      ((listBound s + permBound s) + (listBound s + permBound s))))) ≤ (s + 2) ^ 5 := by
  have he : (s + 2) ^ 5 =
      16 + (s + 1 + (listBound s + (listBound s +
        ((listBound s + permBound s) + (listBound s + permBound s))))) +
        (s ^ 5 + 6 * s ^ 4 + 32 * s ^ 3 + 70 * s ^ 2 + 75 * s + 9) := by
    unfold listBound permBound
    ring
  rw [he]
  exact Nat.le_add_right _ _

end Payload

namespace Internal

variable {d : ℕ} (q : Internal d)

def payload : Payload :=
  ⟨q.degree, q.cover.generators.map q.cover.group.subtype,
    q.cover.relations.map q.cover.group.subtype,
    q.left.project q.cover.group.subtype, q.right.project q.cover.group.subtype⟩

def measure : ℕ := 16 + q.payload.encode.length

theorem decode : Payload.decode q.payload.encode = some q.payload := Payload.decode_encode _

theorem degree_le_measure : q.degree ≤ q.measure := by
  simp only [measure, Payload.encode, List.length_append, Codec.nat_length, payload]
  omega

theorem min_measure : 16 ≤ q.measure := Nat.le_add_right _ _

theorem logOrder_le_measure : q.logOrder ≤ q.measure ^ 2 :=
  le_trans q.logOrder_le (Nat.pow_le_pow_left q.degree_le_measure _)

theorem visible_target : q.payload.lifts = q.cover.group.subtype '' q.target := by
  rw [target, Set.image_inter q.cover.group.subtype_injective]
  exact congrArg₂ (· ∩ ·) (q.left.project_correct q.cover.group.subtype)
    (q.right.project_correct q.cover.group.subtype)

theorem compressed_size (h : q.Compact) : q.measure ≤ (q.degree + 2) ^ 5 := by
  obtain ⟨hg, hr, hl, hu⟩ := h
  apply le_trans _ (Payload.polynomial _)
  simp only [measure, Payload.encode, Payload.bodyCodec, Codec.pair, payload,
    List.length_append, Codec.nat_length]
  refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add ?_ (Nat.add_le_add ?_
    (Nat.add_le_add ?_ ?_))) _) _
  · exact Payload.list_length _ (by simpa using hg)
  · exact Payload.list_length _ (by simpa using hr)
  · exact Payload.coset_length _ (by simpa [GeneratorCoset.project] using hl)
  · exact Payload.coset_length _ (by simpa [GeneratorCoset.project] using hu)

def numberedReply (r : q.Reply) : Option (GeneratorCoset (Perm q.degree)) :=
  r.map (GeneratorCoset.project q.cover.group.subtype)

def encodeReply (r : q.Reply) : Bits :=
  (Payload.cosetCodec q.degree).option.put (q.numberedReply r)

theorem decode_reply (r : q.Reply) :
    (Payload.cosetCodec q.degree).option.decode (q.encodeReply r) = some (q.numberedReply r) :=
  Codec.decode_put _ _

theorem visible_reply (r : q.Reply) (h : q.Good r) :
    (GeneratorCoset.interpret (q.numberedReply r)).solutions = q.payload.lifts := by
  rw [q.visible_target, ← h.1]
  cases r with
  | none => exact (Set.image_empty _).symm
  | some a => exact a.project_correct _

theorem reply_size (r : q.Reply) (h : q.Good r) :
    (q.encodeReply r).length ≤ (q.degree + 2) ^ 5 := by
  apply le_trans _ (Payload.polynomial _)
  cases r with
  | none =>
    change 1 ≤ _
    omega
  | some a =>
    have he := Payload.coset_length (a.project q.cover.group.subtype)
      (by simpa [GeneratorCoset.project] using h.2 a rfl)
    change (true :: (Payload.cosetCodec q.degree).put (a.project q.cover.group.subtype)).length ≤ _
    rw [List.length_cons]
    omega

end Internal

end GI.Faithful
