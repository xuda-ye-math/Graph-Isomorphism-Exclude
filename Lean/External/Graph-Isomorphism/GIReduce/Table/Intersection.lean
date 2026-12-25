module

public import GIReduce.Table.Wreath

@[expose] public section

/-!
# One short request costs one faithful solve

The listed costs include preparation of the three compressed lists and
the inverse images of the output generators and representative. The
exponent for each stabilizer-chain operation is an explicit parameter.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

def shortWork (p : Parameters) (e : ℕ) : Monomial :=
  Monomial.plus ⟨0, 5 + e⟩ (p.faithfulWork.substitute ⟨0, 2⟩)

namespace WreathRequest

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)
    {p : Parameters} (S : Services p d) (e : ℕ) (w : WreathRequest d G)

def units : ℕ :=
  w.measure R + (w.group R).gens.length + w.left.generators.length +
    w.right.generators.length + ((w.input R).degree ^ 2 + 1)

theorem units_bound : w.units R ≤ w.measure R ^ 5 := by
  have hn := w.min_measure R
  have hg := le_trans (w.ambient_le R)
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  have hl := w.lists_le R
  have hd : (w.input R).degree ^ 2 ≤ w.measure R ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, Nat.pow_mul]
    exact Nat.pow_le_pow_left (le_trans (Nat.le_add_right _ _) (w.degree_le R)) _
  have hm := Nat.le_self_pow (by decide : 4 ≠ 0) (w.measure R)
  have he := Nat.mul_le_mul_left (w.measure R ^ 4) hn
  rw [units, Nat.pow_succ _ 4]
  omega

def plan : Query (fun x : Input d => x.Reply) w.Reply :=
  .charge (w.units R * w.measure R ^ e) (.ask (w.input R) fun a => .done (w.recover R a))

def solve : Result w.Reply :=
  Batch.execute S.solve w.q (w.plan R e)

theorem solve_answer :
    (w.solve R S e).answer = w.recover R (S.solve (w.input R)).answer := by
  rw [solve, Batch.execute_answer]
  rfl

theorem solve_correct (hc : S.Correct) : w.Good (s := s) (w.solve R S e).answer := by
  rw [solve_answer]
  exact w.recover_good R _ (S.correct hc _)

theorem solve_cost_eq :
    (w.solve R S e).tree.cost =
      w.units R * w.measure R ^ e + (S.solve (w.input R)).tree.cost := by
  rw [solve, Batch.execute_cost]
  simp [plan, Query.totalCost, Query.localCost, Query.requests]

theorem solve_cost (hd : 5 ≤ d) (hc : S.Correct) (hp : S.Priced) :
    (w.solve R S e).tree.cost ≤ (shortWork p e).eval (Scales.mk d).F (w.measure R) := by
  let sc := Scales.mk d
  have hn : 2 ≤ w.measure R := le_trans (by decide) (w.min_measure R)
  rw [solve_cost_eq]
  apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hn)
  apply Nat.add_le_add
  · change _ ≤ sc.F ^ 0 * w.measure R ^ (5 + e)
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (w.units_bound R)
  · have h := S.cost hd hc hp (w.input R)
    rw [budget_eq_eval] at h
    rw [Monomial.substitute_eval]
    apply le_trans h
    apply p.faithfulWork.mono_size
    change _ ≤ sc.F ^ 0 * w.measure R ^ 2
    rw [Nat.pow_zero, Nat.one_mul]
    exact w.degree_le R

end WreathRequest

end GI.Tables
