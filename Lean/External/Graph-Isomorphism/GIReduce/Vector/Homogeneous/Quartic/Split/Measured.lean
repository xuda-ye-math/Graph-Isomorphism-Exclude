module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Action

@[expose] public section

/-!
# The spare unit of weight in a homogeneous split

The ordered comparisons and the attachment together consume two
fourth-power units. A single extra denominator probe on a block of at
most half the parent mass consumes at most one further unit.
-/

noncomputable section

namespace GI.Tasks.Branch.Series

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {I α β : Type} {Reply : I → Type} {b m : ℕ} {test : β → Prop}
    {S : Series go Reply} {f : R.ShortAnswers C} {tag : I → Kind} {l : List I}

theorem SplitLedger.two_units (h : S.SplitLedger f tag l b)
    (hr : ∀ z ∈ l, S.guard z) :
    ((l.flatMap (fun z => (S.part z).visits f)).map
      (fun q => B.weight (B.next x q))).sum ≤ 2 * B.mass x ^ 4 := by
  rw [S.total_weight,two_mul]
  exact (S.weighted_rows f tag l hr h.small h.kind).trans (add_le_add h.one h.many)

theorem probe_weight (probe : Fragment go β test True m 0 0 0)
    (hm : (2:ℝ) * m ≤ B.mass x) :
    ((probe.visits f).map (fun q => B.weight (B.next x q))).sum ≤ B.mass x ^ 4 := by
  have hw := sum_scaled (a := 1) (b := 4) (g := fun q => B.weight (B.next x q))
    (h := fun q => B.mass (B.next x q)^4) (probe.visits f)
    (fun q => by rw [one_mul]; exact (B.weight_bounds _).2)
  rw [one_mul] at hw
  have hf : ((probe.visits f).map (fun q => B.mass (B.next x q)^4)).sum ≤ (m:ℝ)^4 := by
    simpa using probe.fourth f True.intro
  refine hw.trans ((mul_le_mul_of_nonneg_left hf (by norm_num)).trans ?_)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 4)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem SplitLedger.probed (h : S.SplitLedger f tag l b)
    (hr : ∀ z ∈ l, S.guard z) (hk : (B.label x).kind = .vector)
    (probe : Fragment go β test True m 0 0 0) (hm : (2:ℝ) * m ≤ B.mass x) :
    B.Allowance x (probe.visits f ++ l.flatMap (fun z => (S.part z).visits f)) := by
  rw [Branch.Allowance,ite_eq_left hk,List.map_append,List.sum_append]
  exact (add_le_add (probe_weight probe hm) (h.two_units hr)).trans_eq (by ring)

end GI.Tasks.Branch.Series
