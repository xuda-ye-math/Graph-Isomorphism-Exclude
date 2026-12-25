module

public import Isomorphism.First.Alternative.Promotion.Price

@[expose] public section

/-!
# Separating the original request

Keep the original ambient generators, both cosets and the degree
in distinct registers. All denominator generators are consumed,
including any redundant identity entries of a faithful cover.
The new denominator field is the empty list.
-/

namespace GI.RAM.FrameTable.Promotion

open GI.Faithful

def degree := Program.seq (.op (.push 24 false)) (readUnary 0 24)

theorem degree_run (s : State) (n : ℕ) (w : Bits) (h : s.reg 24 = []) :
    RunsTo degree (s.set 0 (Codec.nat.put n ++ w)) ((s.set 24 (Codec.nat.put n)).set 0 w)
      (4*n+5) := by
  have hp := Executes.op (s.set 0 (Codec.nat.put n ++ w)) (.push 24 false)
  rw [Op.apply,Op.cost,State.set_other _ (show 24 ≠ 0 by decide),h] at hp
  have he := hp.seq (readUnary_exec _ (show 0 ≠ 24 by decide) n w rfl)
  rw [State.set_here,State.swap_set _ (show 24 ≠ 0 by decide),State.set_set,State.set_set,
    State.swap_set _ (show 0 ≠ 24 by decide)] at he
  exact he.within.mono (by omega)

def lists := Program.seq extract WindowInput.Pair.dropList

variable {n : ℕ} (gs rs : List (Window.Table n))

theorem lists_run (s : State) (hs : Open s) (w : Bits) :
    RunsTo lists (s.set 0 (list gs ++ (list rs ++ w))) ((s.set 0 w).set 1 (list gs))
      (100*(n+1)^2*gs.length + 17*(n+1)^2*rs.length + 22) := by
  have hg := extract_run gs (list rs ++ w) (s.set 0 (list gs ++ (list rs ++ w)))
    rfl (hs.atZero _)
  rw [State.set_set] at hg
  have he := hg.seq (WindowInput.Pair.dropList_run rs w _ rfl hs.h₂ hs.h₁₅)
  rw [State.swap_set _ (show 1 ≠ 0 by decide),State.set_set] at he
  exact he.mono (by omega)

def store := Program.seq (.op (.push 0 false)) (.seq (move 0 23) (move 1 22))

theorem store_run (s : State) (hs : Free s) (h₂₂ : s.reg 22 = []) (h₂₃ : s.reg 23 = [])
    (w u : Bits) :
    RunsTo store ((s.set 0 w).set 1 u) ((s.set 22 u).set 23 (false :: w))
      (10*(false::w).length + 10*u.length + 9) := by
  have hp := Executes.op ((s.set 0 w).set 1 u) (.push 0 false)
  rw [Op.apply,Op.cost,State.set_other _ (show 0 ≠ 1 by decide),State.set_here,
    State.swap_set _ (show 0 ≠ 1 by decide), State.set_set] at hp
  have hw := move_empty (s.set 1 u) (show 0 ≠ 23 by decide) (by decide) (by decide)
    (false :: w) (hs 0 (by decide)) h₂₃ (hs 19 (by decide))
  rw [State.swap_set _ (show 1 ≠ 23 by decide)] at hw
  have hu := move_empty (s.set 23 (false :: w)) (show 1 ≠ 22 by decide) (by decide) (by decide)
    u (hs 1 (by decide)) h₂₂ (hs 19 (by decide))
  rw [State.swap_set _ (show 23 ≠ 22 by decide)] at hu
  rw [State.swap_set _ (show 0 ≠ 1 by decide)]
  apply (hp.within.seq (hw.seq hu)).mono
  omega

variable {d : ℕ} (x : Faithful.Input d)

def saved (s : State) := ((s.set 24 (Codec.nat.put x.degree)).set 22 (list (ambient x))).set 23
  (false :: cosets x)

def split := Program.seq degree (.seq lists store)

theorem saved_free {s : State} (h : Free s) : Free (saved x s) :=
  ((h.set (by decide) _).set (by decide) _).set (by decide) _

theorem split_run (s : State) (hs : Free s)
    (h₂₂ : s.reg 22 = []) (h₂₃ : s.reg 23 = []) (h₂₄ : s.reg 24 = []) :
    RunsTo split (s.set 0 x.payload.encode) (saved x s) (200*width x.degree) := by
  let rs := relations x.toInternal
  let g := list (ambient x)
  let u := s.set 24 (Codec.nat.put x.degree)
  have ht : Free u := hs.set (by decide) _
  have he := (degree_run s x.degree (g ++ (list rs ++ cosets x)) h₂₄).seq
    ((lists_run (ambient x) rs u ht.open' (cosets x)).seq
      (store_run u ht h₂₂ h₂₃ (cosets x) g))
  apply he.mono
  have hr : rs.length ≤ x.degree^2 := by
    rw [show rs = relations x.toInternal from rfl, relations,List.length_map]
    exact x.compact.2.1
  have hu := count_time hr
  have hg := count_time (ambient_count x)
  have hw := cosets_length x
  have hl : g.length ≤ width x.degree := short_size _ (ambient_count x)
  have hn := width_ge (n := x.degree)
  rw [Nat.mul_assoc 100,Nat.mul_assoc 17]
  omega

end GI.RAM.FrameTable.Promotion
