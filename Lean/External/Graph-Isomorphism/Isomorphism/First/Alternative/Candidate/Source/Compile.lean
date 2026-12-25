module

public import Isomorphism.First.Alternative.Candidate.Source.Eval
public import Isomorphism.First.Alternative.Candidate.Source.Tagged
public import Isomorphism.First.Alternative.Candidate.Source.Loop

@[expose] public section

/-!
# Compiling an ordinary call block to two entry points

The exponent of the time bound is unchanged. A fixed syntactic
multiplier accounts for all saved control bits, dispatch tests and
loop polling, summed over all interruptions.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM GI.RAM.Driver

variable {X E : Type*} {C : Channel X E} {p : Block} {s t : Stores E} {l : List X} {n : ℕ}

theorem Eval.path (h : Eval C p s t l n) :
    Path C (compile C.saved C.stop p).resume (compile C.saved C.stop p).enter
      s t l (factor p * n) := by
  induction h with
  | basic run _ =>
    rw [factor,Nat.one_mul]
    exact .done run
  | call x w =>
    exact Path.ask (n := 1) (m := 1) (C.yield_run x w) (.done (fun _ => (Executes.skip _).within))
  | @seq p q _ _ _ l r n m left right ih jh =>
    dsimp only [compile,sequence,factor]
    have hl := left.length_le
    have hr := right.length_le
    exact (ih.series left.good (jh.tagged right.good (right_route C _ _))
      (left_route C _ _)).mono (by simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]; omega)
  | @branch b f p q _ _ _ _ test run ih =>
    dsimp only [compile,choose,factor]
    have hl := run.length_le
    cases f
    · exact ((ih.tagged run.good (right_route C _ _)).front (Leads.no test)).mono
        (by simp only [Bool.false_eq_true,↓reduceIte,Nat.mul_add,Nat.add_mul,Nat.mul_one]; omega)
    · exact ((ih.tagged run.good (left_route C _ _)).front (Leads.yes test)).mono
        (by simp only [↓reduceIte,Nat.mul_add,Nat.add_mul,Nat.mul_one]; omega)
  | stop clean test =>
    dsimp only [compile,repeatBody,factor]
    exact (Path.done (n := 7) (fun a => (cycle_stop (clean a) (test a)).within)).mono
      (by omega)
  | step clean test body _ ih jh =>
    have hl := body.length_le
    dsimp only [compile,repeatBody,factor] at jh ⊢
    exact (Path.iteration clean test ih jh).mono
      (by simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]; omega)

end GI.Graph.FirstPlans.Alternative.Candidate.Source
