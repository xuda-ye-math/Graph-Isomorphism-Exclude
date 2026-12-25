module

public import GIModel.Codec
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Checked labels, length-indexed arrays and permutation tables

The inverse of a permutation is reconstructed by searching for preimages.
Neither the inverse nor a proof of bijectivity is transmitted.
-/

namespace GI.Codec

def option {α : Type} (c : Codec α) : Codec (Option α) where
  put
    | none => [false]
    | some a => true :: c.put a
  read
    | [] => none
    | false :: w => some (none, w)
    | true :: w => (c.read w).map fun p => (some p.1, p.2)
  spec := by
    rintro (_ | ⟨_ | _, w⟩) (_ | a) r <;>
      simp [Option.map_eq_some_iff, c.spec]

def readLabel (n k : Nat) : Option (Fin n) :=
  if h : 1 ≤ k ∧ k ≤ n then some ⟨k - 1, by omega⟩ else none

theorem readLabel_iff (n k : Nat) (v : Fin n) :
    readLabel n k = some v ↔ k = v.val + 1 := by
  unfold readLabel
  split
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

def label (n : Nat) : Codec (Fin n) :=
  nat.via (fun i => i.val + 1) (readLabel n) (readLabel_iff n)

@[simp] theorem label_length {n : Nat} (v : Fin n) :
    ((label n).put v).length = v.val + 2 := nat_length _

def asVector {α : Type} (n : Nat) (xs : List α) : Option (Fin n → α) :=
  if h : xs.length = n then some (fun i => xs[i.val]'(by omega)) else none

theorem asVector_iff {α : Type} (n : Nat) (xs : List α) (f : Fin n → α) :
    asVector n xs = some f ↔ xs = List.ofFn f := by
  constructor
  · intro h
    unfold asVector at h
    split at h
    · rename_i e
      injection h with hf
      subst f
      exact List.ext_getElem (by simp [e]) (by intros; simp)
    · contradiction
  · rintro rfl
    simp [asVector]

def vector {α : Type} (c : Codec α) (n : Nat) : Codec (Fin n → α) :=
  c.list.via List.ofFn (asVector n) (asVector_iff n)

theorem vector_length_le {α : Type} (c : Codec α) {n : Nat} (f : Fin n → α)
    (k : Nat) (h : ∀ i, (c.put (f i)).length ≤ k) :
    ((c.vector n).put f).length ≤ n + 1 + n * k := by
  have bound := c.list_length_le (List.ofFn f) k (by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact h i)
  rw [List.length_ofFn] at bound
  exact bound

def lookupInverse {n : Nat} (f : Fin n → Fin n) (i : Fin n) : Fin n :=
  let j := (List.ofFn f).idxOf i
  if h : j < n then ⟨j, h⟩ else i

theorem lookupInverse_apply {n : Nat} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    σ (lookupInverse σ i) = i := by
  have h := List.idxOf_lt_length_iff.mpr (List.mem_ofFn.mpr (σ.surjective i))
  have e := List.getElem_idxOf h
  rw [List.getElem_ofFn] at e
  rw [List.length_ofFn] at h
  simpa only [lookupInverse, dite_eq_left h] using e

def checkPerm {n : Nat} (f : Fin n → Fin n) : Option (Equiv.Perm (Fin n)) :=
  let g := lookupInverse f
  if h : (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) then
    some ⟨f, g, h.1, h.2⟩
  else none

theorem checkPerm_iff {n : Nat} (f : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    checkPerm f = some σ ↔ f = ⇑σ := by
  constructor
  · intro h
    unfold checkPerm at h
    dsimp only at h
    split at h
    · injection h with e
      subst σ
      rfl
    · contradiction
  · rintro rfl
    have h : (∀ i, lookupInverse σ (σ i) = i) ∧ (∀ i, σ (lookupInverse σ i) = i) :=
      ⟨fun i => σ.injective (lookupInverse_apply σ (σ i)), lookupInverse_apply σ⟩
    simp only [checkPerm, dite_eq_left h, Option.some.injEq]
    exact Equiv.ext fun _ => rfl

def permutation (n : Nat) : Codec (Equiv.Perm (Fin n)) :=
  ((label n).vector n).via (fun σ => ⇑σ) checkPerm checkPerm_iff

def answer (n : Nat) := (permutation n).option

theorem permutation_length_le {n : Nat} (σ : Equiv.Perm (Fin n)) :
    ((permutation n).put σ).length ≤ n + 1 + n * (n + 1) := by
  apply vector_length_le (label n) (⇑σ)
  intro i
  rw [label_length]
  omega

theorem answer_length_le {n : Nat} (a : Option (Equiv.Perm (Fin n))) :
    ((answer n).put a).length ≤ n + 2 + n * (n + 1) := by
  cases a with
  | none => change 1 ≤ _; omega
  | some σ =>
    change (true :: (permutation n).put σ).length ≤ _
    rw [List.length_cons]
    have := permutation_length_le σ
    omega

end GI.Codec
