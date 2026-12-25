module

public import Isomorphism.First.Quartic.First.Replay.Tape
public import Isomorphism.First.Alternative.Promotion.Move

@[expose] public section

/-!
# Inserting the observed answer in the replay transcript

No canonical representative is imposed on an answer. The program
records the complete bit string it receives and keeps the caller's
suffix intact.
-/

namespace GI.Quartic.Large.Replay

open GI.RAM GI.RAM.Driver

def advance (i : ℕ) :=
  Program.seq (recover i) (.seq (save 0 1 2) (FrameTable.Promotion.move 1 0))

theorem advance_exec {i : ℕ} (s : State) (hi : 19 < i)
    (h₀ : s.reg 0 = []) (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])
    (h₁₉ : s.reg 19 = []) (r v tail : Bits) :
    RunsTo (advance i) ((s.set 0 r).set i (record v tail))
      ((s.set 0 (record r v)).set i tail) (26*v.length+37*r.length+43) := by
  let t := s.set i tail
  have ht₀ : t.reg 0 = [] := by rw [State.set_other _ (by omega : 0 ≠ i),h₀]
  have ht₁ : t.reg 1 = [] := by rw [State.set_other _ (by omega : 1 ≠ i),h₁]
  have ht₂ : t.reg 2 = [] := by rw [State.set_other _ (by omega : 2 ≠ i),h₂]
  have ht₁₉ : t.reg 19 = [] := by rw [State.set_other _ (by omega : 19 ≠ i),h₁₉]
  have ha := recover_exec (s.set 0 r) (show 2 < i by omega) (by simp [h₁]) (by simp [h₂]) v tail
  have hb := save_exec ((t.set 1 v).set 0 r) (show 0 ≠ 1 by decide)
    (show 0 ≠ 2 by decide) (by decide) r (State.set_here ..) (by simp [ht₂])
  rw [State.set_set,State.set_eq _ (show (t.set 1 v).reg 0 = [] by simp [ht₀]),
    State.set_other _ (show 1 ≠ 0 by decide),State.set_here,State.set_set] at hb
  have hc := FrameTable.Promotion.move_empty t (show 1 ≠ 0 by decide)
    (by decide) (by decide) (record r v) ht₁ ht₀ ht₁₉
  rw (occs := .pos [2]) [State.swap_set _ (show 0 ≠ i by omega)] at ha
  rw [State.swap_set _ (show 0 ≠ 1 by decide)] at ha
  rw [State.swap_set _ (show i ≠ 0 by omega)] at hc
  apply (ha.within.seq (hb.within.seq hc)).mono
  rw [record_length]
  omega

end GI.Quartic.Large.Replay
