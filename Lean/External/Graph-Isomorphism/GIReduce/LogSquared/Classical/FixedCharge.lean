module

public import GIReduce.LogSquared.Classical.Elimination
public import GITheory.LogSquared.Classical.Tuples

@[expose] public section

/-!
# Total pivot queries for all fixed equations and the final selection

The two runs use different spaces. Fixed equations act on the dual,
while independence tests act on the primal. Neither performs an
equality test on subspaces.
-/

namespace GI.LogSquared.Classical.Twist.Data.Elimination
open Module Natural

variable {E : Type} [Field E] [DecidableEq E] {V : Type} [AddCommGroup V] [Module E V]

def run (s : List V) : List (Dual E V) → Plan E V (List V)
  | [] => .done s
  | f :: fs => (reduce f s).bind fun t => run t fs

def choose (s : List V) : List (Dual E V) → Plan E V (List (Dual E V))
  | [] => .done []
  | f :: fs => (find f s).bind fun
    | none => choose s fs
    | some x => (Counted.collect (applyRow f x) s).bind fun t =>
        (choose t fs).bind fun l => .done (f::l)

theorem run_spec (s : List V) (fs : List (Dual E V)) :
    Counted service (run s fs) (solve s fs) (fs.length*(2*s.length)) := by
  induction fs generalizing s with
  | nil => exact Counted.ret _ _ _
  | cons f fs ih =>
    rw [run,solve,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine (reduce_spec f s).bind ?_
    simpa only [cut_length] using ih (cut f s)

theorem choose_spec (s : List V) (fs : List (Dual E V)) :
    Counted service (choose s fs) (selectForms s fs) (fs.length*(2*s.length)) := by
  induction fs generalizing s with
  | nil => exact Counted.ret _ _ _
  | cons f fs ih =>
    rw [choose,selectForms,List.length_cons,Nat.succ_mul,Nat.add_comm,
      two_mul,add_assoc]
    refine (find_spec f s).bind ?_
    cases pivot f s with
    | none => exact (ih s).relax (by rw [two_mul]; omega)
    | some x =>
      refine (rows_spec f x s).bind ?_
      simpa only [List.length_map,two_mul] using (ih (s.map (removeAt f x))).map (f :: ·)

variable {G I : Type} [Group G] [MulAction G I] [DecidableEq I]
    (ρ : G →* (V ≃ₗ[E] V)) (t : List G) (u : List I) (s : List V) (fs : List (Dual E V))

def allFixed : Plan E (Dual E V) (List (Dual E V)) :=
  (Counted.collect (fun i => run fs (tests ρ t i s)) u).bind fun l => .done l.flatten

theorem allFixed_spec :
    Counted service (allFixed ρ t u s fs) (samples ρ t u s fs)
      (u.length * ((t.length*s.length)*(2*fs.length))) := by
  have he (i : I) := (run_spec fs (tests ρ t i s)).relax
    (Nat.mul_le_mul_right _ (tests_length ρ t i s))
  exact (Counted.collect_spec he u).map List.flatten

theorem final_spec :
    Counted service (choose s (samples ρ t u s fs)) (seeds ρ t u s fs)
      ((u.length*fs.length)*(2*s.length)) := by
  simpa only [seeds,samples_length] using choose_spec s (samples ρ t u s fs)

end GI.LogSquared.Classical.Twist.Data.Elimination
