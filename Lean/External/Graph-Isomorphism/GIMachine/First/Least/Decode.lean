module

public import GIMachine.First.Least.Row
public import GIMachine.First.Request.Prepare

@[expose] public section

/-!
# Decoding a count and a parent array

Register seven holds the parent count while the zero-based array is
decoded. It is reused as a temporary only after the count has been
attached, leaving register zero as the only modified register.
-/

namespace GI.RAM.First.Least

open Window

def stash := Program.seq readNumber (transfer 3 7)

def finish := Program.seq (prependUnary 7 6) (.seq (transfer 6 7) (transfer 7 0))

def decode := Program.seq stash (.seq readVector finish)

theorem stash_run (s : State) (hl : low s) (m : ℕ) (w : Bits) :
    RunsTo stash (s.set 0 (numeral m ++ w)) ((s.set 7 (ones m)).set 0 w)
      (50*(m+1)^2) := by
  have h := readNumber_run m w (s.set 0 (numeral m ++ w)) (State.set_here ..)
    (hl 2 (by decide)) (hl 3 (by decide)) (hl 4 (by decide))
  rw [State.set_set] at h
  have ht := transfer_exec ((s.set 0 w).set 3 (ones m)) (show 3 ≠ 7 by decide)
    (ones m) (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show (s.set 0 w).reg 3 = [] from hl 3 (by decide)),
    State.set_other _ (show 7 ≠ 3 by decide),State.set_other _ (show 7 ≠ 0 by decide),
    hl 7 (by decide),List.append_nil,ones_reverse,ones_length,State.swap_set _ (show 0 ≠ 7 by decide)]
    at ht
  exact (h.seq ht.within).mono (by nlinarith)

theorem finish_run (s : State) (hl : low s) (m : ℕ) (v : Bits) :
    RunsTo finish ((s.set 7 (ones m)).set 6 v) (s.set 0 (Codec.nat.put m ++ v))
      (5*m+7+10*(Codec.nat.put m ++ v).length) := by
  let w := Codec.nat.put m ++ v
  have a := prependUnary_exec ((s.set 7 (ones m)).set 6 v) (show 7 ≠ 6 by decide) m (by simp)
  rw [State.set_here,State.swap_set _ (show 6 ≠ 7 by decide),State.set_set,State.set_set,State.set_eq _
    (hl 7 (by decide))] at a
  have b := transfer_exec (s.set 6 w) (show 6 ≠ 7 by decide) w rfl
  rw [State.set_set,State.set_eq _ (hl 6 (by decide)),State.set_other _ (show 7 ≠ 6 by decide),
    hl 7 (by decide),List.append_nil] at b
  have c := transfer_exec (s.set 7 w.reverse) (show 7 ≠ 0 by decide) w.reverse rfl
  rw [State.set_set,State.set_eq _ (hl 7 (by decide)),State.set_other _ (show 0 ≠ 7 by decide),
    hl 0 (by decide),List.append_nil,List.reverse_reverse,List.length_reverse] at c
  exact (a.seq (b.seq c)).within.mono (by unfold w; omega)

theorem decode_run {n m : ℕ} (f : Fin n → ℕ) (hm : m < n) (hf : ∀ i, f i < n)
    (s : State) (hl : low s) :
    RunsTo decode (s.set 0 (numeral m ++ row (List.ofFn f)))
      (s.set 0 (Codec.nat.put m ++ (Codec.nat.vector n).put f)) (220*(n+1)^3) := by
  let u := s.set 7 (ones m)
  have hd : clearRow (u.set 0 (row (List.ofFn f))) :=
    ⟨⟨hl 2 (by decide),hl 3 (by decide),hl 4 (by decide)⟩,hl 5 (by decide)⟩
  have hr := readVector_run f hf _ (State.set_here ..) hd (hl 6 (by decide))
  rw [State.set_set,State.set_eq _ (show u.reg 0 = [] from hl 0 (by decide))] at hr
  have ht := (stash_run s hl m _).seq (hr.seq (finish_run s hl m _))
  refine ht.mono ?_
  rw [List.length_append,Codec.nat_length]
  have hs := Codec.vector_length_le Codec.nat f n (fun i =>
    (Codec.nat_length (f i)).le.trans (hf i))
  have hh := Nat.pow_le_pow_left (show m+1 ≤ n+1 by omega) 2
  ring_nf at hh hs ⊢
  omega

end GI.RAM.First.Least
