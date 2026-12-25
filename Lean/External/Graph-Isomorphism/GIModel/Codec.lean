module

public import GIModel.Program
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Self-delimiting binary representations

A parser returns its unconsumed suffix. Both directions of the parser law
are required, including on malformed input. A natural number is a sequence
of one bits followed by a zero. Graph labels are one-based on the wire.
-/

namespace GI

structure Codec (α : Type) where
  put : α → Bits
  read : Bits → Option (α × Bits)
  spec : ∀ w x rest, read w = some (x, rest) ↔ w = put x ++ rest

namespace Codec

variable {α β : Type} (c : Codec α) (d : Codec β)

@[simp] theorem read_put (x : α) (rest : Bits) :
    c.read (c.put x ++ rest) = some (x, rest) := (c.spec _ _ _).2 rfl

def decode (w : Bits) : Option α := do
  let (a, rest) ← c.read w
  if rest.isEmpty then some a else none

theorem decode_iff {w : Bits} {x : α} : c.decode w = some x ↔ w = c.put x := by
  constructor
  · intro h
    unfold decode at h
    cases e : c.read w with
    | none => simp [e] at h
    | some pair =>
      rcases pair with ⟨y, _ | ⟨b, tail⟩⟩
      · simp [e] at h
        subst y
        simpa using (c.spec _ _ _).mp e
      · simp [e] at h
  · rintro rfl
    have e := c.read_put x []
    simp only [List.append_nil] at e
    simp [decode, e]

@[simp] theorem decode_put (x : α) : c.decode (c.put x) = some x := (c.decode_iff).mpr rfl

theorem injective : Function.Injective c.put := by
  intro x y e
  have h := congrArg c.decode e
  simpa using h

def pair : Codec (α × β) where
  put x := c.put x.1 ++ d.put x.2
  read w := do
    let (x, w') ← c.read w
    let (y, w'') ← d.read w'
    pure ((x, y), w'')
  spec := by
    rintro w ⟨x, y⟩ rest
    constructor
    · intro h
      simp [Option.bind_eq_some_iff, c.spec, d.spec] at h
      obtain ⟨a, t, rfl, b, r, rfl, rfl, rfl, rfl⟩ := h
      simp
    · rintro rfl
      simp

/-- Restrict the range of an existing representation by a checked partial inverse. -/
def via (f : β → α) (g : α → Option β)
    (law : ∀ a b, g a = some b ↔ a = f b) : Codec β where
  put b := c.put (f b)
  read w := do
    let (x, w') ← c.read w
    let y ← g x
    pure (y, w')
  spec := by
    intro w x rest
    simp [Option.bind_eq_some_iff, c.spec, law]

def unary (n : Nat) : Bits := List.replicate n true ++ [false]

def readUnary : Bits → Option (Nat × Bits)
  | [] => none
  | false :: w => some (0, w)
  | true :: w => (readUnary w).map (fun p => (p.1 + 1, p.2))

theorem readUnary_iff (w : Bits) (n : Nat) (r : Bits) :
    readUnary w = some (n, r) ↔ w = unary n ++ r := by
  induction w generalizing n with
  | nil => cases n <;> simp [readUnary, unary, List.replicate_succ]
  | cons b w ih =>
    cases b <;> cases n <;>
      simp [readUnary, unary, List.replicate_succ, Option.map_eq_some_iff, ih]

def nat : Codec Nat := ⟨unary, readUnary, readUnary_iff⟩

@[simp] theorem nat_length (n : Nat) : (nat.put n).length = n + 1 := by
  simp [nat, unary]

def readMany : Nat → Bits → Option (List α × Bits)
  | 0, w => some ([], w)
  | n + 1, w => do
    let (x, r) ← c.read w
    let (xs, t) ← readMany n r
    pure (x :: xs, t)

theorem readMany_iff (m : Nat) (w : Bits) (xs : List α) (r : Bits) :
    c.readMany m w = some (xs, r) ↔ xs.length = m ∧ w = xs.flatMap c.put ++ r := by
  induction m generalizing w xs with
  | zero => cases xs <;> simp [readMany, eq_comm]
  | succ m ih =>
    cases xs with
    | nil => simp [readMany, Option.bind_eq_some_iff]
    | cons x xs =>
      simp [readMany, Option.bind_eq_some_iff, c.spec, ih, and_comm]

def list : Codec (List α) where
  put xs := nat.put xs.length ++ xs.flatMap c.put
  read w := do
    let (n, r) ← nat.read w
    c.readMany n r
  spec := by
    intro w xs r
    simp [Option.bind_eq_some_iff, nat.spec, readMany_iff]

theorem list_length_le (xs : List α) (k : Nat) (h : ∀ x ∈ xs, (c.put x).length ≤ k) :
    (c.list.put xs).length ≤ xs.length + 1 + xs.length * k := by
  suffices (xs.flatMap c.put).length ≤ xs.length * k by
    simpa [list] using this
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm (xs.length * k)]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

end Codec
end GI
