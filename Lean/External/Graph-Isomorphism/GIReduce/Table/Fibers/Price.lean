module

public import GIReduce.Table.Fibers.Binomial

@[expose] public section

/-!
# A uniform charge for the bounded attempt

The attempt has the same upper bound on success and failure. A single
failed expansion cannot increase the next round's input. Recompression
uses the faithful domain, never the potentially larger Boolean action.
-/

namespace GI.Tables.Bounded

theorem reserve_bound {cap s : ℕ} (hc : 16 ≤ cap) (hs : s ≤ cap) :
    reserve cap (s ^ 2) ≤ cap ^ 12 := by
  have ht : 2 ≤ cap := by omega
  have hh : cap * (1 + 2 * s ^ 2) + 1 ≤ cap ^ 5 := by
    have hsq := Nat.pow_le_pow_left hs 2
    have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) cap
    have hu := Nat.mul_le_mul_left (cap ^ 2) hc
    have hl : 1 + 2 * s ^ 2 ≤ cap ^ 3 := by rw [Nat.pow_succ cap 2]; omega
    exact Size.add ht (Size.mul (Size.one (le_refl _)) hl) (Nat.one_le_pow _ _ (by omega))
  have he : cap + 1 ≤ cap ^ 2 :=
    Size.add ht (Size.one (le_refl _)) (Size.one (by omega))
  rw [reserve, scan, show 12 = 2 + 5 * 2 from rfl, Nat.pow_add cap 2, Nat.pow_mul]
  exact Nat.mul_le_mul he (Nat.pow_le_pow_left hh _)

end GI.Tables.Bounded

namespace GI.Graph.Payload

open GI.Tables GI.Bound

variable (w : Payload) (d k e : ℕ)

/-- An orbit per row, both scans of its color fiber and all correction
and compression visits. The initial and final lists have separate reserves. -/
def boundedUnits :=
  w.size + w.body.1.length + (w.p + w.x) ^ 2 +
    w.x * Bounded.reserve (w.cap d k) ((w.p + w.x) ^ 2)

theorem visits_le_units :
    Fibers.visits w.unrestricted w.rowAction w.body.2 (w.cap d k)
      (List.finRange w.x) (Fibers.compress w.unrestricted w.unrestricted.gens) ≤
      w.boundedUnits d k := by
  have hc := w.min_cap d k
  have he := Fibers.visits_le w.unrestricted w.rowAction w.body.2 (w.cap d k)
    (by omega) (List.finRange w.x) _ (Fibers.compress_length w.unrestricted w.unrestricted.gens)
  rw [List.length_finRange] at he
  exact le_trans he (Nat.le_add_left _ _)

theorem bounded_units_le : w.boundedUnits d k ≤ w.cap d k ^ 14 := by
  let D := w.cap d k
  have ht := w.size_inputs
  have hc : 16 ≤ D := w.min_cap d k
  have hw : w.size ≤ D := w.size_le_cap d k
  have hs : w.p + w.x ≤ D := by omega
  have hu := Size.mul (Size.one (by omega : w.x ≤ D)) (Bounded.reserve_bound hc hs)
  have h := Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 2 ≤ 13)
  have h₂ := le_trans (Nat.pow_le_pow_left hs 2) h
  have hm := Nat.le_self_pow (by decide : 13 ≠ 0) D
  have hv := Nat.mul_le_mul_left (D ^ 13) hc
  change w.x * Bounded.reserve D ((w.p + w.x) ^ 2) ≤ D ^ 13 at hu
  dsimp only [D] at *
  rw [boundedUnits, Nat.pow_succ _ 13]
  omega

def boundedCost := w.boundedUnits d k * w.cap d k ^ e

def boundedWork (k e : ℕ) : Monomial := ⟨14 + e, (k+1) * (14 + e)⟩

theorem bounded_price :
    w.boundedCost d k e ≤ (boundedWork k e).eval (Scales.mk d).F w.size := by
  apply le_trans (Nat.mul_le_mul_right _ (w.bounded_units_le d k))
  rw [← Nat.pow_add, cap, Nat.mul_pow, ← Nat.pow_mul]
  exact le_rfl

theorem bounded_budget :
    w.boundedCost d k e ≤ Budget 1 (boundedWork k e).param
      (4 * (boundedWork k e).size) w.encode.length d :=
  w.to_budget (w.bounded_price d k e)

end GI.Graph.Payload
