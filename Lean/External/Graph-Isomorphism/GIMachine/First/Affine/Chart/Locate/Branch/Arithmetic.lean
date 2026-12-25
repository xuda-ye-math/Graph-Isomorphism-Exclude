module

public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.First.Cap.Log
public import GITheory.Table.Fixed.Alternating.Large

@[expose] public section

/-!
# Bounded arithmetic for the alternating recognition test

The loop stores the smaller of a factorial and an input cap. Capping
either factor before multiplication gives the same capped result.
The comparison threshold can therefore be evaluated without producing
its full unary expansion.
-/

namespace GI.RAM.First.Affine.Chart.Locate.Branch

open Formula GI.Tables.Fixed.Recognition

theorem cap_mul (c x y : ℕ) : min c (x * min c y) = min c (x * y) := by
  by_cases hy : y ≤ c
  · rw [min_eq_right hy]
  rw [min_eq_left (le_of_not_ge hy)]
  by_cases hx : x = 0
  · simp [hx]
  have h := Nat.le_mul_of_pos_left c (Nat.pos_of_ne_zero hx)
  rw [min_eq_left h, min_eq_left (h.trans (Nat.mul_le_mul_left _ (le_of_not_ge hy)))]

theorem cap_product (c x y : ℕ) :
    min c (min c x * min c y) = min c (x * y) := by
  rw [cap_mul, Nat.mul_comm (min c x), cap_mul, Nat.mul_comm y]

theorem half_count (n : ℕ) :
    (∑ i ∈ Finset.range n, if 2 * (i + 1) ≤ n then 1 else 0) = n / 2 := by
  rw [← Finset.sum_filter]
  have he : {i ∈ Finset.range n | 2 * (i + 1) ≤ n} = Finset.range (n / 2) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  simp [he]

variable {α : Type} {Γ : Context α} {c n : α → ℕ}

theorem half (hn : Num Γ n) : Num Γ (fun a => n a / 2) := by
  have ht := (Num.const Γ.bind 2).mul ((Num.index Γ).add (Num.const _ 1))
  exact (Num.sum' hn (ht.iteLe hn.lift (Num.const _ 1) (Num.const _ 0))).congr
    (fun _ => half_count _)

theorem factorial (hc : Num Γ c) (hn : Num Γ n) :
    Num Γ (fun a => min (c a) (n a).factorial) := by
  let f := fun a i => ones (min (c a) (Nat.factorial i))
  let Δ := (Γ.bindFin n).adjoin (fun z => f z.1 z.2.val)
  refine Word.iterateFin (v := f) (Cap.minimum hc (Num.const Γ 1)).ones hn ?_ hc ?_
  · have cap : Num Δ (fun z => c z.1) := hc.pull Sigma.fst (fun k => some (some k))
      (fun _ _ => rfl)
    have idx : Num Δ (fun z => z.2.val) := (Num.finIndex Γ n).pull id some (fun _ _ => rfl)
    have value : Num Δ (fun z => min (c z.1) z.2.val.factorial) := Word.input Δ none
    apply (Cap.minimum cap ((idx.add (Num.const _ 1)).mul value)).ones.congr
    intro z
    simp only [f, Nat.factorial_succ, cap_mul]
  · intro a i _
    simp only [f, ones_length]
    exact min_le_left _ _

theorem capped_limit (hc : Num Γ c) (hn : Num Γ n) :
    Num Γ (fun a => min (c a) (limit (n a))) := by
  have hf := factorial hc (half hn)
  have hp := Cap.capped hc ((Num.const Γ 97).mul hn)
  exact (Cap.minimum hc (hf.mul hp)).congr (fun _ => cap_product _ _ _)

end GI.RAM.First.Affine.Chart.Locate.Branch
