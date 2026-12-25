module

public import GIMachine.First.Wreath.Greedy.TransitionWord

@[expose] public section

/-!
# Inserting the selected permutation into the source packet
-/

namespace GI.RAM.First.Blocks.Greedy

open GI.Faithful Formula

def complete (v : Instance) (π : Perm v.arity) : Data v.degree v.arity where
  shift := v.input.shift
  matching := π
  ambient := v.input.ambient
  stabilizers := v.input.stabilizers
  cells := v.input.cells

def reply (v : Instance) : Option (Perm v.arity) → Bits
  | none => [false]
  | some π => true :: (complete v π).encode

def emitReply (front back w : Bits) :=
  if w.headD false then true :: (front ++ (current w ++ back)) else [false]

theorem emitReply_eq (v : Instance) :
    emitReply v.leading v.body (trace v v.arity) = reply v v.result := by
  change emitReply v.leading v.body (state v.arity v.result) = _
  cases v.result with
  | none => rfl
  | some π =>
    rw [state,emitReply,ite_eq_left (by rfl),current_active,reply]
    simp only [complete,Data.encode,Instance.leading,Instance.body,Instance.columns,Instance.matrix,
      List.append_assoc]

def context : Context Instance := ⟨Unit,fun _ => Instance.wire⟩

theorem program_word : Word context (fun v => reply v v.result) := by
  have w : Word context Instance.wire := Word.input context ()
  have front := leading_word (v := id) w
  have body := body_word (v := id) w
  have t := walk_word (v := id) w
  exact (t.iteTop ((Word.bit _ true).append
    (front.append ((current_word t).append body))) (Word.bit _ false)).congr emitReply_eq

theorem compile (deg : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ (x : State) (v : Instance),
      (∀ i, 30+deg ≤ i → x.reg i = []) →
      RunsTo p (x.set 0 v.wire) (x.set 0 (reply v v.result)) (A * (v.wire.length+2)^b) := by
  obtain ⟨p,_,⟨A,b,bound⟩,run⟩ := program_word.assign (fun _ => 0)
    (base := 30+deg) (dst := 0) (by intro; omega) (by omega)
  refine ⟨p,A,b,fun x v hs => ?_⟩
  have free : ∀ i, 30+deg ≤ i → (x.set 0 v.wire).reg i = [] := by
    intro i hi
    rw [State.set_other _ (show i ≠ 0 by omega),hs i hi]
  have h := run (x.set 0 v.wire) v (v.wire.length+1) (fun _ => rfl)
    (fun _ => Nat.le_succ _) (by rw [State.set_here]; omega) free
  rw [State.set_set] at h
  exact h.mono (bound _)

end GI.RAM.First.Blocks.Greedy
