module

public import GIModel.Vector
public import GIMachine.Encoding.Unary

@[expose] public section

/-!
# Wire format for permutation tables

The header encodes the size. Each entry is one-based. Sequential parsing
also works when another record follows the permutation in the same register.
-/

namespace GI.RAM

variable {n : Nat}

def entries (f : Fin n → Fin n) : Bits :=
  (List.ofFn f).flatMap (Codec.label n).put

theorem permutation_put (σ : Equiv.Perm (Fin n)) :
    (Codec.permutation n).put σ = Codec.nat.put n ++ entries σ := by
  change Codec.nat.put (List.ofFn (⇑σ)).length ++ entries σ = _
  rw [List.length_ofFn]

theorem positive_put (σ : Equiv.Perm (Fin n)) :
    (Codec.answer n).put (some σ) = true :: (Codec.nat.put n ++ entries σ) := by
  change true :: (Codec.permutation n).put σ = _
  rw [permutation_put]

def identityEntries (n : Nat) : Bits :=
  (List.finRange n).flatMap fun i => Codec.nat.put (i.val + 1)

theorem entries_refl (n : Nat) : entries (Equiv.refl (Fin n)) = identityEntries n := by
  unfold entries
  rw [List.ofFn_eq_map, List.flatMap_map]
  rfl

@[simp] theorem identityEntries_zero : identityEntries 0 = [] := rfl

theorem identityEntries_succ (n : Nat) :
    identityEntries (n + 1) = identityEntries n ++ Codec.nat.put (n + 1) := by
  unfold identityEntries
  rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

def readField : Nat → Bits → Option (Nat × Bits)
  | 0, w => Codec.nat.read w
  | i + 1, w => do
      let (_, rest) ← Codec.nat.read w
      readField i rest

theorem readField_list (xs : List (Fin n)) (i : Nat) (hi : i < xs.length) (tail : Bits) :
    ∃ after, readField i (xs.flatMap (Codec.label n).put ++ tail) =
      some (xs[i].val + 1, after) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc]
    change ∃ after, readField i (Codec.nat.put (x.val + 1) ++ _) = _
    cases i with
    | zero => exact ⟨_, Codec.nat.read_put _ _⟩
    | succ i =>
      rw [readField, Codec.read_put]
      exact ih i (by simpa using hi)

theorem readField_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) (tail : Bits) :
    ∃ after, readField i.val (entries σ ++ tail) = some ((σ i).val + 1, after) := by
  have h := readField_list (List.ofFn (⇑σ)) i.val (by simp) tail
  simpa [entries] using h

def lookup (i : Nat) (w : Bits) : Option Nat := do
  let (m, body) ← Codec.nat.read w
  if i < m then return (← readField i body).1 else none

theorem lookup_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) (tail : Bits) :
    lookup i.val ((Codec.permutation n).put σ ++ tail) = some ((σ i).val + 1) := by
  obtain ⟨after, ha⟩ := readField_perm σ i tail
  simp [lookup, permutation_put, i.isLt, ha]

theorem lookup_outside (σ : Equiv.Perm (Fin n)) {i : Nat} (hi : n ≤ i) (tail : Bits) :
    lookup i ((Codec.permutation n).put σ ++ tail) = none := by
  simp [lookup, permutation_put, Nat.not_lt.mpr hi]

end GI.RAM
