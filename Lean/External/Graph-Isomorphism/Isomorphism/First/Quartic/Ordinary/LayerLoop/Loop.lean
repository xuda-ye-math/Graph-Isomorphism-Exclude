module

public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Turn
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Stack
public import Isomorphism.First.Quartic.Ordinary.Regular.Splice

@[expose] public section

/-!
# Replaying the structural transcript

Each live event performs exactly one synchronous call. The induction
advances the cut between the served and unserved parts of the log.
It does not require unique requests or a functional reply relation.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Source.Machine

open GI.RAM GI.Quartic.Large.Replay
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Eval)

variable {m : ℕ} {ok : Source → Prop} (R : Machine ok (3+m))

def turn := Program.seq (archive (34+m)) R.code

def loop : Block :=
  .loop (.top 0) (.seq (.basic (.op (.pop 0)))
    (.seq .call (.basic (.seq (advance (34+m)) R.turn))))

def power := max 1 R.b

def fee (x : Source) := (R.A+200) * x.total ^ R.power

theorem cost (x : Source) {n : ℕ} (hn : n ≤ 200*x.total) :
    n + R.A*x.total^R.b ≤ R.fee x := by
  have hw : 0 < x.total := by unfold total; omega
  have h₁ : x.total ≤ x.total^R.power := Nat.le_self_pow (by unfold power; omega) _
  have h₂ := Nat.pow_le_pow_right hw (le_max_right 1 R.b)
  rw [fee,Nat.add_mul,Nat.add_comm n]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (hn.trans (Nat.mul_le_mul_left _ h₁))

variable (x : Source) (hx : ok x)

include hx

theorem turn_run (pre rem : List (Bits × Bits)) (h : pre ++ rem = x.log) :
    Batch R.turn (slot (k := m) (d := x.d) (x.saved pre))
      (held (event x.answer rem) (record (x.saved pre) []))
      (1+(30*(x.saved pre).length+13)+R.A*x.total^R.b) := by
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
    have ha := x.saved_le h
    have hb := x.saved_le hm
    rw [show x.saved more = record (v z) (x.saved pre) from x.saved_snoc _ _,record_length] at hb
    have hw : 2 ≤ x.total := by unfold total; omega
    have hf := R.cost x (n := 1+(1+1+(1+1+(1+(26*(x.saved pre).length+37*(v z).length+43)+
      (1+(30*(record (v z) (x.saved pre)).length+13)))))) (by rw [record_length]; omega)
    rw [List.length_cons,Nat.succ_mul _ (R.fee x)]
    omega

end GI.Quartic.OrdinaryRAM.Regular.Layers.Source.Machine
