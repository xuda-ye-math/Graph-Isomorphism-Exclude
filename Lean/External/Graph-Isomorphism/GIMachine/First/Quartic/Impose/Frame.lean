module

public import GIMachine.First.Listed.Load

@[expose] public section

/-!
# Nested stack headers above the lower frame

The register at 42+deg stores a later caller's input. The load and release
lemmas below only require the six registers starting at 48+deg to be free,
so the header is preserved alongside the original table.
-/

namespace GI.RAM.First.Quartic.Impose

open GI.RAM.First.Listed

variable (deg : ℕ) (s : State) (b : Bits) (p m : ℕ)
    (hh : high (deg+18) s) (h₀ : s.reg 0 = [])

include hh h₀ in
theorem load_frame (h₁ : s.reg 1 = []) (hb : s.reg (30+deg) = b) (x : Bits) :
    RunsTo (load deg) (s.set 0 (Codec.nat.put p ++ (Codec.nat.put m ++ x)))
      (bank (deg+20) (loaded deg s b p m) x []) (loadFee b.length p m x.length) := by
  let t := s.set (30+(deg+20)) b
  let u := t.set (48+deg) (ones p)
  let v := loaded deg s b p m
  have h₄₈ : t.reg (48+deg) = [] :=
    (State.set_other _ (by omega) _).trans (hh _ (by omega))
  have h₄₉ : u.reg (49+deg) = [] := by
    rw [show u = _ from rfl,State.set_other _ (by omega),show t = _ from rfl,
      State.set_other _ (by omega)]
    exact hh _ (by omega)
  have eq (i : ℕ) (hi : i ≠ 48+deg) (hj : i ≠ 49+deg) (ht : i ≠ 30+(deg+20)) :
      v.reg i = s.reg i := loaded_reg s hi hj ht
  have cp := copy_exec (s.set 0 (Codec.nat.put p ++ (Codec.nat.put m ++ x)))
    (show 30+deg ≠ 30+(deg+20) by omega) (show 30+deg ≠ 1 by omega) (by omega) h₁
  rw [State.set_other _ (by omega),hb,State.set_other _ (by omega),hh _ (by omega),
    List.append_nil,State.swap_set _ (show 0 ≠ 30+(deg+20) by omega)] at cp
  have a := take_run t p (Codec.nat.put m ++ x) (by omega) h₄₈
  have c := take_run u m x (by omega) h₄₉
  have e := park_run v x (deg+20) ((eq 0 (by omega) (by omega) (by omega)).trans h₀)
    ((eq 1 (by omega) (by omega) (by omega)).trans h₁)
    ((eq _ (by omega) (by omega) (by omega)).trans (hh _ (by omega)))
    ((eq _ (by omega) (by omega) (by omega)).trans (hh _ (by omega)))
  exact (cp.within.seq (a.seq (c.seq e))).mono (by unfold loadFee; omega)

include hh h₀ in
theorem release_frame (y : Bits) :
    RunsTo (release deg) (bank (deg+20) (loaded deg s b p m) [] y)
      (s.set 0 (Codec.nat.put p ++ (Codec.nat.put m ++ y))) (releaseFee b.length p m y.length) := by
  let t := s.set (30+(deg+20)) b
  let u := t.set (48+deg) (ones p)
  let v := loaded deg s b p m
  have h₄₈ : t.reg (48+deg) = [] :=
    (State.set_other _ (by omega) _).trans (hh _ (by omega))
  have h₄₉ : u.reg (49+deg) = [] := by
    simp (disch := omega) only [u,t,State.set_other]
    exact hh _ (by omega)
  have eq (i : ℕ) (hi : i ≠ 48+deg) (hj : i ≠ 49+deg) (ht : i ≠ 30+(deg+20)) :
      v.reg i = s.reg i := loaded_reg s hi hj ht
  have a := unpark_run v y (deg+20) ((eq 0 (by omega) (by omega) (by omega)).trans h₀)
    ((eq _ (by omega) (by omega) (by omega)).trans (hh _ (by omega)))
    ((eq _ (by omega) (by omega) (by omega)).trans (hh _ (by omega)))
  have c := put_run u m y (by omega) h₄₉
  have e := put_run t p (Codec.nat.put m ++ y) (by omega) h₄₈
  let z := Codec.nat.put p ++ (Codec.nat.put m ++ y)
  have endFrame := clear_exec (t.set 0 z) (30+(deg+20)) b
    (by simp (disch := omega) only [t,State.set_other,State.set_here])
  rw [State.swap_set _ (show 0 ≠ 30+(deg+20) by omega),show t = _ from rfl,
    State.set_set,s.set_eq (hh _ (by omega))] at endFrame
  exact (a.seq (c.seq (e.seq endFrame.within))).mono (by unfold releaseFee; omega)

end GI.RAM.First.Quartic.Impose
