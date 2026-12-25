module

public import GITheory.Bound.Intersection.Enumeration
public import GITheory.Bound.Cost.SmallDomain

@[expose] public section

/-!
# Charges for elementary enumeration

The units here are list visits, equality tests and group operations. Every
duplicate-elimination pass reserves a complete scan for each entry. These
are mathematical operation counts. A RAM realization must still bound the
cost of one visit or group operation on its actual representation.
-/

namespace GI.Faithful.Enumeration

variable {G : Type*} [Group G] [DecidableEq G]

omit [DecidableEq G] in
theorem raw_length (gens xs : List G) :
    (raw gens xs).length = gens.length + xs.length + xs.length + xs.length * xs.length + 1 := by
  simp only [raw, List.length_cons, List.length_append, List.length_map, List.length_flatMap,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- A full suffix scan per item covers membership checks during deduplication. -/
def scanCharge (n : ℕ) : ℕ := 8 * (n + 1) ^ 2

def wordsCharge (gens : List G) : ℕ → ℕ
  | 0 => 1
  | n + 1 => wordsCharge gens n + scanCharge (raw gens (words gens n)).length

/-- One subgroup enumeration for each membership test used by compression. -/
def compressCharge (B : ℕ) : List G → ℕ
  | [] => 1
  | _ :: xs => compressCharge B xs + (wordsCharge (compressWith (member B) xs) B + (B + 2))

/-- Two searches, each loading two subgroups, then the generator scan. -/
def charge (B : ℕ) (a b : GeneratorCoset G) : ℕ :=
  2 * (wordsCharge a.generators B + wordsCharge b.generators B + scanCharge B) +
    compressCharge B (common B a.generators b.generators)

variable {W B : ℕ}

private theorem add_power {m x y : ℕ} (hw : 32 ≤ W) (hx : x ≤ W ^ m) (hy : y ≤ W ^ m) :
    x + y ≤ W ^ (m + 1) := by
  apply le_trans (Nat.add_le_add hx hy)
  rw [← Nat.mul_two, Nat.pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem scan_power {n m : ℕ} (hw : 32 ≤ W) (hn : n + 1 ≤ W ^ m) :
    scanCharge n ≤ W ^ (1 + m * 2) := by
  rw [scanCharge, Nat.pow_add, Nat.pow_one, Nat.pow_mul]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hn _)

omit [DecidableEq G] in
theorem raw_power (hw : 32 ≤ W) {gens xs : List G}
    (hg : gens.length ≤ W) (hx : xs.length ≤ W) :
    (raw gens xs).length + 1 ≤ W ^ 3 := by
  rw [raw_length]
  have h₂ := Nat.mul_le_mul hx hx
  have h₃ := Nat.mul_le_mul_left W hw
  have h₄ := Nat.mul_le_mul_left (W * W) hw
  rw [Nat.pow_succ, Nat.pow_two]
  omega

variable [Finite G]

theorem words_charge_bound (hw : 32 ≤ W) (hc : Nat.card G ≤ W)
    {gens : List G} (hg : gens.length ≤ W) {n : ℕ} (hn : n ≤ W) :
    wordsCharge gens n ≤ W ^ 9 := by
  have he (m : ℕ) : wordsCharge gens m ≤ 1 + m * W ^ 7 := by
    induction m with
    | zero => simp [wordsCharge]
    | succ m ih =>
      rw [wordsCharge, Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.add_le_add ih (scan_power hw (raw_power hw hg
        (le_trans (nodup gens m).length_le_natCard hc)))
  apply le_trans (he n)
  apply add_power (m := 8) hw (Nat.one_le_pow _ _ (by omega))
  rw [Nat.pow_succ' (n := 7)]
  exact Nat.mul_le_mul_right _ hn

theorem compress_charge_bound (hw : 32 ≤ W) (hc : Nat.card G ≤ W)
    (hb : B ≤ W) (l : List G) (hl : l.length ≤ W) :
    compressCharge B l ≤ W ^ 12 := by
  have he (xs : List G) (hx : xs.length ≤ W) :
      compressCharge B xs ≤ 1 + xs.length * W ^ 10 := by
    induction xs with
    | nil => simp [compressCharge]
    | cons x xs ih =>
      have ht : xs.length ≤ W := le_trans (Nat.le_succ _) hx
      have hl' := (compressWith_sublist (member B) xs).length_le.trans ht
      rw [compressCharge, List.length_cons, Nat.succ_mul, ← Nat.add_assoc 1]
      apply Nat.add_le_add (ih ht)
      apply add_power (m := 9) hw (words_charge_bound hw hc hl' hb)
      have hm := Nat.mul_le_mul_left W hw
      apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < W) (by decide : 2 ≤ 9))
      rw [Nat.pow_two]
      omega
  apply le_trans (he l hl)
  apply add_power (m := 11) hw (Nat.one_le_pow _ _ (by omega))
  rw [Nat.pow_succ' (n := 10)]
  exact Nat.mul_le_mul_right _ hl

theorem charge_bound (hw : 32 ≤ W) (hc : Nat.card G ≤ B) (hb : B ≤ W)
    (a b : GeneratorCoset G) (ha : a.generators.length ≤ W) (hb' : b.generators.length ≤ W) :
    charge B a b ≤ W ^ 13 := by
  have hcard := le_trans hc hb
  have hcommon : (common B a.generators b.generators).length ≤ W :=
    le_trans (List.length_filter_le _ _) ((nodup _ _).length_le_natCard.trans hcard)
  unfold charge
  apply add_power (m := 12) hw _ (compress_charge_bound hw hcard hb _ hcommon)
  rw [Nat.pow_succ' (n := 11)]
  apply Nat.mul_le_mul (by omega)
  apply add_power (m := 10) hw
    (add_power hw (words_charge_bound hw hcard ha hb) (words_charge_bound hw hcard hb' hb))
  have hm := Nat.mul_le_mul_left W hw
  have hsq : B + 1 ≤ W ^ 2 := by rw [Nat.pow_two]; omega
  exact le_trans (scan_power hw hsq) (Nat.pow_le_pow_right (by omega) (by decide))

theorem affordable_charge {d : ℕ} (q : Input d) (hd : 5 ≤ d) (h : affordable d q.degree) :
    charge q.degree.factorial q.left q.right ≤ (2 ^ d) ^ 13 := by
  have hs := degree_square h hd
  exact charge_bound (Nat.pow_le_pow_right (show 0 < 2 by decide) hd)
    (order_bound q.toInternal) (factorial_le h) _ _
    (le_trans q.compact.2.2.1 hs) (le_trans q.compact.2.2.2 hs)

/-- A fixed polynomial cost per primitive preserves the parameter bound. -/
theorem affordable_weighted {d : ℕ} (q : Input d) (hd : 5 ≤ d)
    (h : affordable d q.degree) (k : ℕ) :
    charge q.degree.factorial q.left q.right * (q.degree + 2) ^ k ≤ (2 ^ d) ^ (13 + k) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (affordable_charge q hd h) (Nat.pow_le_pow_left (base_le h hd) _)

end GI.Faithful.Enumeration
