module

public import GIMachine.First.Parent.Locate
public import GIMachine.Graph.Rooted.Formula.Substitution
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# Exact bounded arithmetic on the period of a point

Only a point period is divided or factored by these formulas. Unary
division counts the positive multiples below the input. The search for
a least divisor includes an extra candidate for the unit input.
-/

namespace GI.RAM.First.Atom.Prime

open Formula

variable {α : Type} {Γ : Context α} {m n : α → ℕ}

theorem locate {v : α → ℕ} {f : α × ℕ → ℕ} (hn : Num Γ n)
    (hf : Num Γ.bind f) (hv : Num Γ v) :
    Num Γ (fun a => Parent.locate (n a) (fun i => f (a,i)) (v a)) := by
  have hit := hf.under.iteEq hv.lift.lift (Num.const _ 1) (Num.const _ 0)
  have c := Num.sum' ((Num.index Γ).add (Num.const _ 1)) hit
  exact Num.sum' hn (c.iteEq (Num.const _ 0) (Num.const _ 1) (Num.const _ 0))

theorem count_div (m n : ℕ) :
    (if n = 0 then 0 else ∑ j ∈ Finset.range m, if (j+1)*n ≤ m then 1 else 0) = m/n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn,← Finset.sum_filter]
  have he : {j ∈ Finset.range m | (j+1)*n ≤ m} = Finset.range (m/n) := by
    ext j
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,
      ← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn)]
    have h := Nat.div_le_self m n
    omega
  rw [he]
  simp

theorem divide (hm : Num Γ m) (hn : Num Γ n) : Num Γ (fun a => m a / n a) := by
  have tests := (((Num.index Γ).add (Num.const _ 1)).mul hn.lift).iteLe
    hm.lift (Num.const _ 1) (Num.const _ 0)
  exact (hn.iteEq (Num.const _ 0) (Num.const _ 0) (Num.sum' hm tests)).congr
    (fun _ => count_div _ _)

def candidate (m i : ℕ) :=
  if m = 1 then (if i = 1 then 1 else 0) else
    if 2 ≤ i then (if i * (m/i) = m then 1 else 0) else 0

theorem factor_eq (m : ℕ) (h : 0 < m) :
    Parent.locate (m+1) (candidate m) 1 = m.minFac := by
  refine Parent.locate_first ⟨m.minFac,Nat.lt_succ_of_le (Nat.minFac_le h)⟩ ?_ ?_
  · change candidate m m.minFac = 1
    by_cases hu : m = 1
    · simp [candidate,hu]
    rw [candidate,ite_eq_right hu,ite_eq_left (Nat.minFac_prime hu).two_le,
      ite_eq_left (Nat.mul_div_cancel' (Nat.minFac_dvd m))]
  · intro j hj
    change j < m.minFac at hj
    by_cases hu : m = 1
    · simp [hu] at hj
      simp [candidate,hu,hj]
    rw [candidate,ite_eq_right hu]
    by_cases he : 2 ≤ j
    · have hn : j * (m/j) ≠ m := fun e =>
        hj.not_ge (Nat.minFac_le_of_dvd he ⟨_,e.symm⟩)
      rw [ite_eq_left he,ite_eq_right hn]
      decide
    rw [ite_eq_right he]
    decide

theorem factor (hm : Num Γ m) (h : ∀ a, 0 < m a) :
    Num Γ (fun a => (m a).minFac) := by
  let i := Num.index Γ
  let one := Num.const Γ.bind 1
  let zero := Num.const Γ.bind 0
  have hd := (i.mul (divide hm.lift i)).iteEq hm.lift one zero
  have hc := hm.lift.iteEq one (i.iteEq one one zero) ((Num.const _ 2).iteLe i hd zero)
  exact (locate (hm.add (Num.const _ 1)) hc (Num.const _ 1)).congr
    (fun a => factor_eq (m a) (h a))

end GI.RAM.First.Atom.Prime
