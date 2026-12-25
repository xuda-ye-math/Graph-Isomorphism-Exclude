module

public import GIMachine.Gate
public import GIMachine.Encoding.Compare

@[expose] public section

/-!
# Equality of natural-number registers

Registers 4 through 6 serve as scratch space. The operands may alias
each other. The comparison restores every input and all scratch space.
-/

namespace GI.RAM.Gate

structure Scratch (s : State) : Prop where
  first : s.reg 4 = []
  second : s.reg 5 = []
  spare : s.reg 6 = []

def external (i : Nat) := i < 4 ∨ 6 < i

theorem Scratch.set {s : State} (h : Scratch s) {i : Nat} (hi : external i) (w : Bits) :
    Scratch (s.set i w) := by
  unfold external at hi
  exact ⟨(State.set_other s (by omega) w).trans h.first,
    (State.set_other s (by omega) w).trans h.second,
    (State.set_other s (by omega) w).trans h.spare⟩

def equal (i j : Nat) : Gate := fun yes no =>
  .seq (copy i 4 6) (.seq (.op (.push 5 false)) (.seq (copy j 5 6) (onEqual 4 5 yes no)))

theorem holds_equal {s : State} {i j x y : Nat} (hc : Scratch s) (hi : external i) (hj : external j)
    (hx : s.reg i = ones x) (hy : s.reg j = ones y) :
    Holds (equal i j) s (decide (x = y)) (17*x + 15*y + 18) := by
  unfold external at hi hj
  intro yes no t n tail
  have left := copy_exec s (i := i) (j := 4) (k := 6) (by omega) (by omega)
    (by decide) hc.spare
  rw [hx, hc.first, List.append_nil, ones_length] at left
  let u := s.set 4 (ones x)
  let v := u.set 5 [false]
  have marker : Executes (.op (.push 5 false)) u v 1 := by
    simpa [Op.apply, Op.cost, u, v, hc.second] using Executes.op u (.push 5 false)
  have right := copy_exec v (i := j) (j := 5) (k := 6)
    (by omega) (by omega) (by decide) (by simp [v, u, hc.spare])
  have value : v.reg j = ones y := by
    rw [show v.reg j = s.reg j by simp [v, u, show j ≠ 4 by omega, show j ≠ 5 by omega], hy]
  rw [value, show v.reg 5 = [false] from State.set_here .., ones_length] at right
  let z := v.set 5 (ones y ++ [false])
  have clean : (z.set 4 []).set 5 [] = s := by
    simp [z, v, u, State.swap_set _ (show 5 ≠ 4 by decide), s.set_eq hc.first, s.set_eq hc.second]
  have test := onEqual_exec (show 4 ≠ 5 by decide)
    (show z.reg 4 = ones x by simp [z, v, u])
    (show z.reg 5 = Codec.nat.put y from State.set_here ..)
    (show RunsTo (if x = y then yes else no) ((z.set 4 []).set 5 []) t n from by
      rw [clean]
      simpa using tail)
  exact (left.within.seq (marker.within.seq (right.within.seq test))).mono (by omega)

end GI.RAM.Gate
