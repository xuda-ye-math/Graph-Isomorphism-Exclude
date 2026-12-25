module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.Replay

@[expose] public section

/-!
# Substitution of replayable pieces

The outer query can choose its next branch from previous answers.
Expanding the recorded visits uses flatMap, preserving both order
and multiplicity even when different branches request the same task.
-/

namespace GI.Faithful.Ordinary.Frame.Bridge

open GI.Bound GI.Tasks

variable {d : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u} {C c : Rules}
    (B : R.Bridge F C c) {I : Type*} {Ans : I → Type}
    (r : ∀ i, R.ShortProgram C (Ans i)) {α β : Type}

private theorem split_sum {J : Type*} (l : List J) (v : J → List I)
    (x y : J → ℕ) (z : I → ℕ) (h : ∀ j, x j = y j + ((v j).map z).sum) :
    (l.map x).sum = (l.map y).sum + ((l.flatMap v).map z).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      List.flatMap_cons,List.map_append,List.sum_append,ih,h]
    omega

variable {B r} {J : Type*} {Reply : J → Type}
    (t : Query Reply α) (g : ∀ q, B.Replay r (Reply q))

def simulate (f : R.ShortAnswers C) :=
  Query.induced (fun q => (g q).view f) (B.see f)

theorem simulate_equal (f : R.ShortAnswers C) :
    Query.induced (fun q => (g q).body) f = simulate g f :=
  funext fun q => (g q).equal f

def substitute : B.Replay r α where
  body := t.substitute fun q => (g q).body
  view f := t.substitute fun q => (g q).view f
  visits f := (t.requests (simulate g f)).flatMap (fun q => (g q).visits f)
  equal f := by rw [Query.run_substitute,Query.run_substitute,simulate_equal]; rfl
  safe f h := by
    unfold ValidShort at h
    rw [Query.requests_substitute,simulate_equal] at h
    have hh (q : J) (hq : q ∈ t.requests (simulate g f)) :=
      (g q).safe f (fun z hz => h z (List.mem_flatMap.mpr ⟨q,hq,hz⟩))
    constructor
    · unfold ValidShort
      rw [Query.requests_substitute]
      intro z hz
      obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
      exact (hh q hq).1 z hz
    intro i hi
    obtain ⟨q,hq,hi⟩ := List.mem_flatMap.mp hi
    exact (hh q hq).2 i hi
  work f := by
    rw [Query.localCost_substitute,Query.localCost_substitute,simulate_equal,Nat.add_assoc]
    exact congrArg (_ + ·) (split_sum (t.requests (simulate g f))
      _ _ _ _ fun q => (g q).work f)
  calls f := by
    rw [Query.requests_substitute,Query.requests_substitute,simulate_equal,
      List.length_flatMap,List.length_flatMap]
    exact split_sum (t.requests (simulate g f)) _ _ _ _ fun q => (g q).calls f

end GI.Faithful.Ordinary.Frame.Bridge
