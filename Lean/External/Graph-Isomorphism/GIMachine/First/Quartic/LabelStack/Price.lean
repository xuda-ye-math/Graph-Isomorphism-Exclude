module

public import GIMachine.First.Quartic.LabelStack.Scan
public import GIReduce.Table.Label.Price

@[expose] public section

/-!
# Charging the private interpreter

Each batch adds two transitions per request and two for the local
setup and continuation. The original volume proof pays for all these
transitions in the existing node allowance.
-/

namespace GI.RAM.First.Quartic.LabelStack

open GI.Tables GI.Tables.Label

variable {I : Type} {n V a b t : ℕ}

theorem charged (l : List I) (v : I → ℕ) :
    charges (fun i => price n a (v i)) l = 2*l.length + price n a (l.map v).sum := by
  rw [charges_eq]
  congr 1
  induction l with
  | nil => simp [price]
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [price,price,price,Nat.mul_add]

theorem node_cost (hn : 2 ≤ n) (hv : 1 ≤ V) {q : ℕ} (hq : q ≤ n^2) :
    2*q+2 ≤ price n 1 V := by
  have hp : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have hr : 2*q+2 ≤ n^2 * n^2 := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ hp)
    omega
  rw [← Nat.pow_add] at hr
  exact (hr.trans (Nat.pow_le_pow_right (by omega : 1 ≤ n) (by decide : 2+2 ≤ 34))).trans
    (price_one n hv)

theorem group_cost (hn : 2 ≤ n) (hv : 1 ≤ V) (l : List I) (v : I → ℕ)
    (hl : l.length ≤ n^2) (hs : (l.map v).sum ≤ V) {U : ℕ} (hu : U ≤ V) :
    1 + (charges (fun i => price n a (v i)) l + (1 + price n b U)) ≤
      price n (1 + (a+b)) V := by
  rw [charged,price_add,price_add]
  have h₁ := node_cost hn hv hl
  have h₂ := price_mono n a hs
  have h₃ := price_mono n b hu
  omega

theorem refine_cost (hn : 2 ≤ n) (hv : 1 ≤ V) (l : List I) (v : I → ℕ)
    (hl : l.length ≤ n^2) (hs : (l.map v).sum ≤ t^2 * V) :
    1 + (charges (fun i => price n a (v i)) l + 1) ≤
      price n (1 + t^2 * a) V := by
  rw [charged,price_add]
  have h₁ := node_cost hn hv hl
  have h₂ := price_mono n a hs
  rw [price_mul] at h₂
  omega

theorem fixed_cost (hn : 2 ≤ n) (hv : 1 ≤ V) (ha : 1 ≤ a) : 1 ≤ price n a V := by
  exact Nat.mul_pos (Nat.mul_pos ha (Nat.pow_pos (by omega : 0 < n))) hv

theorem total_cost {H J : Type} [Group H] {M K : Subgroup H}
    {D : Scheme H M K} (L : Side H I) (B : Side H J)
    (hn : 2 ≤ n) (hf : D.Fits a b) (ha : a ≤ n) (hb : b ≤ n)
    (hl : L.rows.length * b ≤ n) (hr : B.rows.length * b ≤ n) :
    price n D.nodes (L.volume B) ≤ n^41 := by
  obtain ⟨_,hb',_,h⟩ := hf.bounds
  have hv : L.volume B ≤ n^2 := max_le (Nat.one_le_pow _ _ (by omega))
    (Size.mul (Size.one ((Nat.le_mul_of_pos_right _ hb').trans hl))
      (Size.one ((Nat.le_mul_of_pos_right _ hb').trans hr)))
  have hz := (Nat.sub_le (2*a) 1).trans (Size.mul (Size.one hn) (Size.one ha))
  have h' := h.trans (Size.mul (Nat.pow_le_pow_left hb 3) hz)
  exact Size.mul (Size.mul h' (le_refl (n^34))) hv

end GI.RAM.First.Quartic.LabelStack
