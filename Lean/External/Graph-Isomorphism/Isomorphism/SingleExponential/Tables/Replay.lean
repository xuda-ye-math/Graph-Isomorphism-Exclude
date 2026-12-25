module

public import Isomorphism.SingleExponential.Tables.Tape

@[expose] public section

/-!
# Replaying the structural transcript

Each live event performs exactly one synchronous call. The induction
advances the cut between the served and unserved parts of the log.
It does not require unique requests or a functional reply relation.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source.TableMachine

open GI.RAM GI.Quartic.Large.Replay
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Eval)

variable {m : ℕ} {ok : Source → Prop} {c : TableScale.Scale} (R : TableMachine c ok (3+m))

def turn := Program.seq (archive (34+m)) R.code

def loop : Block :=
  .loop (.top 0) (.seq (.basic (.op (.pop 0)))
    (.seq .call (.basic (.seq (advance (34+m)) R.turn))))

def power := max 1 R.b

def fee (x : Source) := (R.A+200) * (x.totalAt c) ^ R.power

theorem cost (x : Source) {n : ℕ} (hn : n ≤ 200*(x.totalAt c)) :
    n + R.A*(x.totalAt c)^R.b ≤ R.fee x := by
  have hw : 0 < (x.totalAt c) := by unfold totalAt; omega
  have h₁ : (x.totalAt c) ≤ (x.totalAt c)^R.power := Nat.le_self_pow (by unfold power; omega) _
  have h₂ := Nat.pow_le_pow_right hw (le_max_right 1 R.b)
  rw [fee,Nat.add_mul,Nat.add_comm n]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (hn.trans (Nat.mul_le_mul_left _ h₁))

variable (x : Source) (hx : ok x)

include hx

theorem turn_run (pre rem : List (Bits × Bits)) (h : pre ++ rem = x.log) :
    Batch R.turn (slot (k := m) (d := x.d) (x.saved pre))
      (held (event x.answer rem) (record (x.saved pre) []))
      (1+(30*(x.saved pre).length+13)+R.A*(x.totalAt c)^R.b) := by
  apply (Stack.archive _).seq
  intro a
  exact R.run ⟨x,hx,pre,rem,h⟩ _ (Stack.ports a _) (Stack.degree a _)

variable {X : Type*} (u v : X → Bits)

theorem loop_run (l : List X) (pre : List (Bits × Bits))
    (h : pre ++ l.map (fun q => (u q,v q)) = x.log) :
    ∃ n, Eval (schedule m x.d u v) R.loop
      (held (event x.answer (l.map (fun q => (u q,v q)))) (record (x.saved pre) []))
      (held (false :: x.answer) (record (x.saved x.log) [])) l n ∧
      n ≤ l.length * R.fee x + 1 := by
  induction l generalizing pre with
  | nil =>
    rw [List.map_nil,List.append_nil] at h
    subst pre
    exact ⟨_,.stop (held_clean rfl _ _) (Stack.top false _ _),by simp⟩
  | cons z l ih =>
    let more := pre ++ [(u z,v z)]
    have hm : more ++ l.map (fun q => (u q,v q)) = x.log := by
      unfold more
      rw [List.append_assoc]
      exact h
    obtain ⟨n,tail,hn⟩ := ih more hm
    let C := schedule m x.d u v
    have read := Eval.basic (C := C) (Stack.pop true (u z) (record (x.saved pre) []))
      (held_clean rfl _ _)
    have ask := single (C := C) rfl z (record (x.saved pre) []) (v := u z) (r := v z) rfl rfl
    have next := R.turn_run x hx more _ hm
    rw [show x.saved more = record (v z) (x.saved pre) from x.saved_snoc _ _] at next tail
    have update := Eval.basic (C := C) ((Stack.advance (v z) (x.saved pre)).seq next)
      (held_clean rfl _ _)
    have body := read.seq (ask.seq update)
    refine ⟨_,.step (held_clean rfl _ _) (Stack.top true _ _) body tail,?_⟩
    have ha := x.saved_le_at c h
    have hb := x.saved_le_at c hm
    rw [show x.saved more = record (v z) (x.saved pre) from x.saved_snoc _ _,record_length] at hb
    have hw : 2 ≤ (x.totalAt c) := by unfold totalAt; omega
    have hf := R.cost x (n := 1+(1+1+(1+1+(1+(26*(x.saved pre).length+37*(v z).length+43)+
      (1+(30*(record (v z) (x.saved pre)).length+13)))))) (by rw [record_length]; omega)
    rw [List.length_cons,Nat.succ_mul _ (R.fee x)]
    omega

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source.TableMachine

/-!
## A uniform layer routine from a next-event formula

The routine executes one initial turn and one further turn per
request. It restores the caller's saved register on termination.
The chosen block is independent of the source, the request type,
the concrete trace and the encoders of requests and replies.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source

open GI.RAM GI.Quartic.Large.Replay
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

variable {m : ℕ} {ok : Source → Prop} {c : TableScale.Scale}

namespace TableMachine

variable (R : TableMachine c ok (3+m))

def routine : Routine where
  code := .seq (.basic (.seq (.op (.push 0 false)) R.turn))
    (.seq R.loop (.basic (.seq (.op (.pop 0)) (release (34+m)))))
  A := R.A+200
  b := R.power+1

theorem run_all (x : Source) (hx : ok x) {X : Type*} (l : List X) (u v : X → Bits)
    (h : l.map (fun q => (u q,v q)) = x.log) :
    ∃ n, Eval (schedule m x.d u v) R.routine.code (slot x.v) (slot x.answer) l n ∧
      n ≤ R.routine.fee (x.totalAt c) := by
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
  have ht : l.length + 1 ≤ (x.totalAt c) := by unfold totalAt; omega
  have h₀ := x.saved_le_at c (pre := []) (rem := x.log) rfl
  have h₁ := x.saved_le_at c (pre := x.log) (rem := []) (List.append_nil _)
  have h₂ : 2 ≤ (x.totalAt c) := by unfold totalAt; omega
  have hf := R.cost x (n := 35+30*(x.saved []).length+18*(x.saved x.log).length)
    (by omega)
  apply le_trans _ (show (l.length+1)*R.fee x ≤ R.routine.fee (x.totalAt c) by
    apply (Nat.mul_le_mul_right _ ht).trans
    rw [Routine.fee,routine]
    dsimp only
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact (Nat.mul_comm _ _).le)
  rw [Nat.succ_mul _ (R.fee x)]
  omega

end TableMachine

theorem NextAt.compile (next : NextAt c ok) (m : ℕ) :
    ∃ r : Routine, ∀ x : Source, ok x → ∀ {X : Type*} (l : List X) (u v : X → Bits),
      l.map (fun q => (u q,v q)) = x.log →
      ∃ n, Eval (schedule m x.d u v) r.code (slot x.v) (slot x.answer) l n ∧
        n ≤ r.fee (2+x.d+c.value x.d+x.v.length+x.log.length+(tape x.log).length) := by
  obtain ⟨R⟩ := machineAt (3+m) next
  refine ⟨R.routine,?_⟩
  intro x hx X l u v h
  exact R.run_all x hx l u v h

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source
