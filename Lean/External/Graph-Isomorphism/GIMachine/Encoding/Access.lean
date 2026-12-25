module

public import GIMachine.Encoding.Perm
public import GIMachine.Encoding.Skip

@[expose] public section

/-!
# A read-only table access implemented by a fixed bit program

The key register holds the index in unary. After execution it holds the
value. Both scratch registers return to the empty state. The entire table,
all other registers and all addressed bits of memory are unchanged.
-/

namespace GI.RAM

variable {i j k l : Nat} {n : Nat}

def access (table key work tmp : Nat) : Program :=
  .seq (copy table work tmp) (.seq (fetchField work key) (clear work))

theorem access_exec (s : State) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (xs : List Nat) (value : Nat) (tail : Bits)
    (hi : s.reg i = fields xs ++ (Codec.nat.put value ++ tail))
    (hj : s.reg j = ones xs.length) (hk : s.reg k = []) (hl : s.reg l = []) :
    ∃ t, Executes (access i j k l) s (s.set j (ones value)) t ∧
      t ≤ 19 * (s.reg i).length + 11 := by
  have hc := copy_exec s hik hil hkl hl
  rw [hk, List.append_nil] at hc
  have h := hc.seq ((fetchField_exec _ hjk.symm xs value tail (by simp [hi]) (by simp [hjk, hj])).seq
    (clear_exec _ k tail (by simp [hjk.symm])))
  simp only [State.set_set, State.swap_set _ hjk, s.set_eq hk] at h
  refine ⟨_, h, ?_⟩
  rw [hi, List.length_append, List.length_append, Codec.nat_length]
  have := length_le_fields xs
  omega

theorem fields_at (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    ∃ front rest, front.length = i ∧
      fields xs = fields front ++ (Codec.nat.put xs[i] ++ rest) := by
  refine ⟨xs.take i, fields (xs.drop (i + 1)), List.length_take_of_le hi.le, ?_⟩
  have h := congrArg fields (List.take_append_drop i xs)
  rw [List.drop_eq_getElem_cons hi] at h
  simpa only [fields, List.flatMap_append, List.flatMap_cons] using h.symm

def tableValues (σ : Equiv.Perm (Fin n)) : List Nat :=
  n :: (List.ofFn (⇑σ)).map (fun x => x.val + 1)

theorem permutation_fields (σ : Equiv.Perm (Fin n)) :
    (Codec.permutation n).put σ = fields (tableValues σ) := by
  rw [permutation_put, tableValues, fields_cons]
  unfold entries fields
  rw [List.flatMap_map]
  rfl

theorem perm_at (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ (front : List Nat) (rest : Bits), front.length = x.val + 1 ∧
      (Codec.permutation n).put σ = fields front ++ (Codec.nat.put ((σ x).val + 1) ++ rest) := by
  have hi : x.val + 1 < (tableValues σ).length := by simp [tableValues]
  obtain ⟨front, rest, hf, e⟩ := fields_at _ _ hi
  refine ⟨front, rest, hf, ?_⟩
  rw [permutation_fields]
  simpa [tableValues] using e

def accessCost (n : Nat) := 19 * (n + 1 + n * (n + 1)) + 11

theorem perm_access (s : State) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (hi : s.reg i = (Codec.permutation n).put σ)
    (hj : s.reg j = ones (x.val + 1)) (hk : s.reg k = []) (hl : s.reg l = []) :
    ∃ t, Executes (access i j k l) s (s.set j (ones ((σ x).val + 1))) t ∧ t ≤ accessCost n := by
  obtain ⟨front, rest, hf, e⟩ := perm_at σ x
  obtain ⟨t, h, b⟩ := access_exec s hik hil hkl hjk front _ rest (hi.trans e) (by rw [hf, hj]) hk hl
  rw [hi] at b
  exact ⟨t, h, b.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Codec.permutation_length_le σ)) _)⟩

end GI.RAM
