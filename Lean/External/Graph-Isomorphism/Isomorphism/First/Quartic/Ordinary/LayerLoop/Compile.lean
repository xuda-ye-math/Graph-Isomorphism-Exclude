module

public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Loop
public import Isomorphism.First.Quartic.Ordinary.Regular.Controller

@[expose] public section

/-!
# A uniform layer routine from a next-event formula

The routine executes one initial turn and one further turn per
request. It restores the caller's saved register on termination.
The chosen block is independent of the source, the request type,
the concrete trace and the encoders of requests and replies.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source

open GI.RAM GI.Quartic.Large.Replay
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

variable {m : ℕ} {ok : Source → Prop}

namespace Machine

variable (R : Machine ok (3+m))

def routine : Routine where
  code := .seq (.basic (.seq (.op (.push 0 false)) R.turn))
    (.seq R.loop (.basic (.seq (.op (.pop 0)) (release (34+m)))))
  A := R.A+200
  b := R.power+1

theorem run_all (x : Source) (hx : ok x) {X : Type*} (l : List X) (u v : X → Bits)
    (h : l.map (fun q => (u q,v q)) = x.log) :
    ∃ n, Eval (schedule m x.d u v) R.routine.code (slot x.v) (slot x.answer) l n ∧
      n ≤ R.routine.fee x.total := by
  let C := schedule m x.d u v
  have enter := Eval.basic (C := C)
    ((Stack.push false x.v).seq (R.turn_run x hx [] _ h)) (held_clean rfl _ _)
  obtain ⟨n,loop,hn⟩ := R.loop_run x hx u v l [] h
  have endClean : C.Good (slot x.answer) := by
    rw [← held_empty]
    exact held_clean rfl _ _
  have exit := Eval.basic (C := C)
    ((Stack.pop false x.answer (record (x.saved x.log) [])).seq
      (Stack.release x.answer (x.saved x.log))) endClean
  have done := enter.seq (loop.seq exit)
  rw [List.nil_append,List.append_nil] at done
  refine ⟨_,done,?_⟩
  have hlen := congrArg List.length h
  rw [List.length_map] at hlen
  have ht : l.length + 1 ≤ x.total := by unfold total; omega
  have h₀ := x.saved_le (pre := []) (rem := x.log) rfl
  have h₁ := x.saved_le (pre := x.log) (rem := []) (List.append_nil _)
  have h₂ : 2 ≤ x.total := by unfold total; omega
  have hf := R.cost x (n := 35+30*(x.saved []).length+18*(x.saved x.log).length)
    (by omega)
  apply le_trans _ (show (l.length+1)*R.fee x ≤ R.routine.fee x.total by
    apply (Nat.mul_le_mul_right _ ht).trans
    rw [Routine.fee,routine]
    dsimp only
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact (Nat.mul_comm _ _).le)
  rw [Nat.succ_mul _ (R.fee x)]
  omega

end Machine

theorem Next.compile (next : Next ok) (m : ℕ) :
    ∃ r : Routine, ∀ x : Source, ok x → ∀ {X : Type*} (l : List X) (u v : X → Bits),
      l.map (fun q => (u q,v q)) = x.log →
      ∃ n, Eval (schedule m x.d u v) r.code (slot x.v) (slot x.answer) l n ∧
        n ≤ r.fee (2+x.d+(Scales.mk x.d).W+x.v.length+x.log.length+(tape x.log).length) := by
  obtain ⟨R⟩ := machine (3+m) next
  refine ⟨R.routine,?_⟩
  intro x hx X l u v h
  exact R.run_all x hx l u v h

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source
