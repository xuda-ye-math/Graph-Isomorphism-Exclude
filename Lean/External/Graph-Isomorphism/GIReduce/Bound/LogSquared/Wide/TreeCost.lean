module

public import GIReduce.Bound.LogSquared.Wide.Tree

@[expose] public section

/-!
# Compiling a balanced structural program

Only call count and local work are multiplied by the visit bound.
The source degree of each child keeps its original exponent.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

namespace Tree

def calls (m : ℕ) := 5 * HeightScale.visitExponent + m

variable (A : Tree F c w u) (f : ∀ z : Packet F c w, z.val.Reply)

theorem priced (main : GI.CFSG) (hj : j.Compact) (hb : A.program.Balanced)
    (hp : A.program.Priced (LogSquaredBudget a b j.measure d) ((d+2+j.degree)^m)) :
    A.run.localCost f ≤ LogSquaredBudget a (HeightScale.visitExponent+b) j.measure d ∧
    (A.run.requests f).length ≤ (d+2+j.degree)^(calls m) ∧
    ∀ z ∈ A.run.requests f, d+2+z.val.sourceDegree ≤ (d+2+j.degree)^u := by
  have hc := A.count f main hb
  rw [run,Query.reindex_requests,Query.reindex_cost]
  refine ⟨?_,?_,?_⟩
  · rw [internal,Query.localCost_bind,Query.localCost,Nat.add_zero]
    have hn := hc.trans ((Nat.pow_le_pow_left (Nat.le_add_right _ 2) _).trans
      (Exact.ordinary _ d _))
    have hh := LogSquaredBudget.product hn (le_refl (LogSquaredBudget a b j.measure d))
    rw [Nat.zero_add] at hh
    exact (A.program.localCost _ _ hp).trans hh
  · rw [List.length_map,internal,Query.requests_bind,Query.requests,List.append_nil,
      calls,pow_add,pow_mul]
    exact (A.program.requests _ _ hp).trans (Nat.mul_le_mul_right _
      (hc.trans (Nat.pow_le_pow_left ((j.compressed_size hj).trans
        (Nat.pow_le_pow_left (by omega) 5)) _)))
  intro z hz
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
  exact y.property hj

variable {hd : 5 ≤ d}

abbrev Build (c : Rules) (w u : ℕ) (hd : 5 ≤ d) :=
  ∀ (j : Internal d) (F : Frame j), F.Exact → 0 < F.taskMass →
    Stair.Hard F hd c → Tree.{i,i} F c w u

variable (T : Build c w u hd)

def resume : Stair.Continuation c w hd where
  expand j F he hr := (T j F he (F.mass_positive.mpr hr.residual.1) hr).run

theorem resume_correct (h : ∀ j F he hm hr, (T j F he hm hr).program.Correct valid) :
    (resume T).Correct := fun _ _ _ _ f => correct _ f (h _ _ _ _ _)

theorem resume_priced (main : GI.CFSG)
    (h : ∀ j F he hm hr, (T j F he hm hr).program.Balanced)
    (hp : ∀ (j : Internal d), j.Compact → ∀ F he hm hr,
      (T j F he hm hr).program.Priced (LogSquaredBudget a b j.measure d) ((d+2+j.degree)^m)) :
    (resume T).Priced a (HeightScale.visitExponent+b) (calls m) u := by
  intro j hj F he hr f
  exact priced _ f main hj (h _ _ _ _ _) (hp j hj _ _ _ _)

end Tree
end GI.LogSquared.Wide
end
