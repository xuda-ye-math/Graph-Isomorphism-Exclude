module

public import Isomorphism.First.Quartic.Ordinary.Suspension.Compile

@[expose] public section

/-!
# Closing the loop and clearing interrupted stacks

The machine can stop while several parent calls are outstanding.
A register-length estimate on the completed loop pays once for
discarding every outstanding frame and the last saved word.
-/

namespace GI.Quartic.OrdinaryRAM.Suspension

open GI.RAM GI.RAM.QuarticSuspension GI.RAM.FrameTable.Promotion
open GI.Graph.FirstPlans.Alternative.Candidate.Source

variable {k d : ℕ} {B : Block} {s : State}

variable {c : Control k} {h : Head} {r : Caller} {x y : Bits} {pre rest : Log} {n : ℕ}

theorem price_bound (B : Block) (x t n u v : ℕ)
    (hu : u ≤ price (x+t+(scale B*n+1)) * (scale B*n+1) + 1)
    (hv : v ≤ price (x+t+(scale B*n+1)) * (scale B*n+1) + 1) :
    1 + (price (x+t+(scale B*n+1)) * (scale B*n+1) + 1) + 8*(1+u+v) ≤
      8192 * (scale B)^2 * (2+x+t+n)^2 := by
  have hp : 0 < scale B := by unfold scale; omega
  have he : 1 + (x+t+(scale B*n+1)) ≤ scale B * (2+x+t+n) := by
    rw [Nat.mul_add]
    have := Nat.le_mul_of_pos_left (2+x+t) hp
    omega
  have hcost : price (x+t+(scale B*n+1)) * (scale B*n+1) ≤
      256 * (scale B * (2+x+t+n))^2 := by
    rw [price,Nat.mul_assoc,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul he (by omega))
  have hz : 0 < (scale B * (2+x+t+n))^2 := Nat.pow_pos (Nat.mul_pos hp (by omega))
  rw [Nat.mul_assoc 8192,← mul_pow]
  omega

theorem initial_root (hs : Ready k d s) (a x : Bits) :
    initial k s a [] x = (s.set (32+k) a).set 0 x := by
  have he : (s.set (32+k) a).reg (33+k) = [] :=
    (State.set_other _ (show 33+k ≠ 32+k by omega) _).trans (hs.quiet _ (by omega))
  rw [initial,base,State.set_eq _ he]

theorem final_form {t : State} (out : Ends k s .root [] y rest t) :
    ∃ stack w, t = stopped k s [] stack (event y rest) w := by
  cases rest with
  | nil => exact ⟨[],[],out⟩
  | cons => exact out

theorem lengths (hs : Ready k d s) {a stack w : Bits} {p : Program}
    (run : RunsTo p ((s.set (32+k) a).set 0 x) (stopped k s [] stack y w) n) :
    stack.length ≤ n ∧ w.length ≤ n := by
  have hu := Driver.register_length run (33+k)
  have hv := Driver.register_length run (34+k)
  simp [stopped,initial,base,hs.quiet (33+k) (by omega)] at hu
  simp [stopped,initial,base,hs.quiet (34+k) (by omega)] at hv
  exact ⟨hu,hv⟩

theorem finish (c : Control k) (hs : Ready k d s)
    (tr : Trace k d B x y (pre ++ rest) n) :
    RunsTo (driver c B) ((s.set (32+k) (tape pre)).set 0 x) (s.set 0 (event y rest))
      (8192 * (scale B)^2 * (2+x.length+(tape pre).length+n)^2) := by
  let f := scale B*n+1
  let cap := x.length + (tape pre).length + f
  have ok : Fits cap f (.start x) .root pre :=
    ⟨le_rfl,Nat.add_le_add_right (Nat.zero_le _) _,Nat.zero_le _⟩
  obtain ⟨t,h,out,_⟩ := expand c hs tr pre rest rfl [] (fun _ => rfl) .root cap ok
  obtain ⟨stack,w,rfl⟩ := final_form out
  rw [List.append_nil,Head.live,Caller.stack,initial_root hs] at h
  have loop := h.prepend (Executes.loop_stop (by simp [Test.eval,stopped])).within
  obtain ⟨hu,hv⟩ := lengths hs loop
  exact (loop.seq (c.clean s hs.quiet stack _ w)).mono (price_bound B _ _ _ _ _ hu hv)

end GI.Quartic.OrdinaryRAM.Suspension
