module

public import GIMachine.Encoding.Access

@[expose] public section

/-!
# Total unary field selection

A missing zero terminator or an index outside the available fields yields
zero. The selection law permits any suffix, including malformed data.
-/

namespace GI.RAM.Formula

def field (w : Bits) (i : ℕ) : ℕ :=
  match readField i w with
  | none => 0
  | some (a, _) => a

@[simp] theorem field_nil (i : ℕ) : field [] i = 0 := by
  cases i <;> rfl

@[simp] theorem field_zero (a : ℕ) (tail : Bits) :
    field (Codec.nat.put a ++ tail) 0 = a := by
  simp [field, readField]

@[simp] theorem field_succ (a i : ℕ) (tail : Bits) :
    field (Codec.nat.put a ++ tail) (i+1) = field tail i := by
  simp [field, readField]

theorem field_skip (xs : List ℕ) (tail : Bits) (i : ℕ) :
    field (fields xs ++ tail) (xs.length + i) = field tail i := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [fields_cons, List.append_assoc, List.length_cons, Nat.succ_add, field_succ, ih]

theorem field_append (xs : List ℕ) (a : ℕ) (tail : Bits) :
    field (fields xs ++ Codec.nat.put a ++ tail) xs.length = a := by
  rw [List.append_assoc, ← Nat.add_zero xs.length, field_skip, field_zero]

theorem field_of_eq {w : Bits} {i a : ℕ} {xs : List ℕ} {tail : Bits}
    (he : w = fields xs ++ (Codec.nat.put a ++ tail)) (hi : xs.length = i) :
    field w i = a := by
  rw [he, ← hi, ← List.append_assoc, field_append]

theorem field_fields (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    field (fields xs) i = xs[i] := by
  obtain ⟨front, rest, len, e⟩ := fields_at xs i hi
  exact field_of_eq e len

theorem field_fields_getD (xs : List ℕ) (i : ℕ) :
    field (fields xs) i = xs[i]?.getD 0 := by
  by_cases hi : i < xs.length
  · rw [field_fields xs i hi, List.getElem?_eq_getElem hi]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    have e := field_skip xs [] (i - xs.length)
    rw [List.append_nil, Nat.add_sub_of_le (by omega), field_nil] at e
    exact e

theorem field_vector {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    field ((Codec.nat.vector n).put v) (i.val+1) = v i := by
  change field (Codec.nat.put (List.ofFn v).length ++ fields (List.ofFn v)) _ = _
  rw [field_succ, field_fields _ _ (by simp), List.getElem_ofFn]

end GI.RAM.Formula
