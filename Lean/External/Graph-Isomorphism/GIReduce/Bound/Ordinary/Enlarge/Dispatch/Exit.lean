module

public import GIReduce.Bound.Ordinary.Enlarge.Terminal
public import GIReduce.Bound.Ordinary.Linear.Dialogue

@[expose] public section

/-!
# Discharging a terminal restoration in the original scope

Check the existing linear route instead of evaluating the task
potential. On success the one remaining quotient is the child's
own top. On failure its mass is positive. Only that branch needs
a recursive call.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Bound

variable {d : ℕ} {j u : Internal d} (F : Frame j) (H : Frame u) (hd : 5 ≤ d)
    (e : ℕ) {c : Rules}
    (ht : H.topLog ≤ F.topLog)
    (hb : packetPrice.eval (Scales.mk d).P u.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure)

include ht hb in
theorem terminal_allowed (h : H.Reached hd) : F.Allowed c (H.question hd).pureTop := by
  have hp := (Scales.mk d).P_pos
  have hx := Nat.succ_pos (Nat.clog 2 j.measure)
  refine ⟨(H.question_bits hd).trans hb,?_,?_,?_⟩
  · rw [H.top_eq hd h]
    exact ht.trans ((show F.topLog ≤ F.scale by unfold scale; omega).trans
      (Nat.le_mul_of_pos_right _ (c.ambient.pos hp hx)))
  · exact Nat.mul_pos (Nat.succ_pos _) (c.base.pos hp hx)
  intro he
  rw [H.index_eq hd,H.top_eq hd h]
  exact (ht.trans he.le).trans (Nat.zero_le _)

def terminal (h : H.Reached hd) : F.Request c :=
  ⟨(H.question hd).pureTop,F.terminal_allowed H hd ht hb h⟩

variable (go : ¬ H.Reached hd → Query (fun y : F.Request c => y.val.Reply) u.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

def exitOrContinue : Query (fun y : F.Request c => y.val.Reply) u.Reply :=
  if h : H.Reached hd then
    .ask (F.terminal H hd ht hb h) fun z =>
      let p := H.process hd e z
      .charge p.2 (.done p.1)
  else .charge (H.actualFee hd e 0) (go h)

theorem unfinished_mass (h : ¬ H.Reached hd) : 0 < H.taskMass :=
  Nat.pos_of_ne_zero (fun hz => h (H.reached_of_zero hd hz))

theorem exit_exact
    (hf : ∀ y ∈ (F.exitOrContinue H hd e ht hb go).requests f, y.val.Good (f y))
    (hg : ∀ h, (∀ y ∈ (go h).requests f, y.val.Good (f y)) → u.Good ((go h).run f)) :
    u.Good ((F.exitOrContinue H hd e ht hb go).run f) := by
  unfold exitOrContinue at hf ⊢
  split
  · rename_i h
    rw [dite_eq_left h] at hf
    exact H.process_good hd e _ (hf _ (List.mem_cons_self ..))
  rename_i h
  rw [dite_eq_right h] at hf
  exact hg h hf

theorem exit_priced {work calls : ℕ}
    (hg : ∀ h, (go h).localCost f ≤ work ∧ ((go h).requests f).length ≤ calls) :
    (F.exitOrContinue H hd e ht hb go).localCost f ≤
      (returnPrice e).eval (Scales.mk d).F u.measure + work ∧
    ((F.exitOrContinue H hd e ht hb go).requests f).length ≤ 1 + calls := by
  unfold exitOrContinue
  split
  · rename_i h
    simp only [Query.localCost,Query.requests,List.length_cons,List.length_nil,Nat.add_zero]
    exact ⟨(H.process_price hd e _).trans (Nat.le_add_right _ _),Nat.le_add_right _ _⟩
  rename_i h
  have h0 := H.actualFee_bound hd e (Nat.zero_le _)
  have hr := Monomial.plus_eval (Internal.linearPrice e) (reading e) (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans u.min_measure)
  exact ⟨Nat.add_le_add (h0.trans ((Nat.le_add_right _ _).trans hr)) (hg h).1,
    (hg h).2.trans (Nat.le_add_left _ _)⟩

end GI.Faithful.Ordinary.Frame
