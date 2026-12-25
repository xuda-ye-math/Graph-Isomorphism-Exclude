module

public import GIMachine.Gate.Field
public import GIMachine.Gate.All
public import GIMachine.Graph.Rows

@[expose] public section

/-!
# Testing membership in a numbered adjacency row

Register 11 holds a full length-prefixed row and possibly more records.
Register 12 holds its length. A negative test visits all fields, while a
positive one can terminate as soon as a matching label is found.
-/

namespace GI.RAM.Gate

theorem allCost_mono {n m u v : Nat} (h : n ≤ m) (f : u ≤ v) :
    allCost n u ≤ allCost m v := by
  unfold allCost
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h (by omega))
    (Nat.mul_le_mul_left _ h)) (Nat.le_refl _)

def contains (target : Nat) : Gate :=
  negate (all 12 13 6 (negate (withField 11 13 16 (equal 16 target))))

def containsCost (n len : Nat) : Nat := allCost n (fieldFee len n n + (32*n+18))

variable {n len target : Nat} {s : State} {row : List (Fin n)} {y : Fin n}

theorem row_field (row : List (Fin n)) (k : Fin row.length) (tail : Bits) :
    ∃ (prefixValues : List Nat) (rest : Bits), prefixValues.length = k.val + 1 ∧
      Degree.rowCode row ++ tail =
        fields prefixValues ++ (Codec.nat.put ((row.get k).val+1) ++ rest) := by
  have hi : k.val + 1 < (row.length :: Degree.labels row).length := by
    simp [Degree.labels]
  obtain ⟨front, rest, h, eq⟩ := fields_at _ _ hi
  refine ⟨front, rest ++ tail, h, ?_⟩
  rw [Degree.rowCode_eq]
  change fields (row.length :: Degree.labels row) ++ tail = _
  rw [eq, List.append_assoc, List.append_assoc]
  simp [Degree.labels]

theorem contains_spec (hc : Scratch s) (hkey : target = 3 ∨ target = 10)
    (hy : s.reg target = ones (y.val + 1)) (tail : Bits)
    (h11 : s.reg 11 = Degree.rowCode row ++ tail) (h12 : s.reg 12 = ones row.length)
    (h13 : s.reg 13 = []) (h16 : s.reg 16 = []) (hlen : (s.reg 11).length ≤ len)
    (hr : row.length ≤ n) :
    Holds (contains target) s (decide (y ∈ row)) (containsCost n len) := by
  let P := fun k : Fin row.length => row.get k ≠ y
  let fee := fieldFee len n n + (32*n+18)
  have test (k : Fin row.length) :
      Holds (negate (withField 11 13 16 (equal 16 target)))
        (s.set 13 (ones (k.val+1))) (decide (P k)) fee := by
    let t := s.set 13 (ones (k.val+1))
    let v := t.set 16 (ones ((row.get k).val+1))
    have ht : Scratch t := hc.set (by unfold external; omega) _
    have hv : Scratch v := ht.set (by unfold external; omega) _
    have testEq := holds_equal hv (i := 16) (j := target)
      (by unfold external; omega) (by unfold external; omega) (State.set_here ..)
      (show v.reg target = ones (y.val+1) by
        simp [v, t, show target ≠ 16 by omega, show target ≠ 13 by omega, hy])
    obtain ⟨prefixValues, rest, size, eq⟩ := row_field row k tail
    have e := holds_withField (table := 11) (key := 13) (dst := 16) ht
      (by unfold external; omega) (by unfold external; omega) (by unfold external; omega)
      (by decide) (by decide) (by simp [t, h16]) prefixValues rest
      (by simp [t, h11, eq]) (by simp [t, size]) testEq
    have same : (!decide ((row.get k).val + 1 = y.val + 1)) = decide (P k) := by
      simp [P, Fin.ext_iff]
    rw [← same]
    apply e.negate.mono
    have e1 : (t.reg 11).length ≤ len := by simpa [t] using hlen
    unfold fee fieldFee
    omega
  have e := (holds_all P h12 h13 hc.spare (by decide) (by decide) (by decide) test).negate
  have equiv : (!decide (∀ k, P k)) = decide (y ∈ row) := by
    rw [Bool.eq_iff_iff]
    simp [P, List.mem_iff_get]
  rw [equiv] at e
  exact e.mono (allCost_mono hr le_rfl)

end GI.RAM.Gate
