module

public import GIMachine.WindowInput.Marks
public import GIMachine.WindowInput.Shift

@[expose] public section

/-!
# Supplying the two copies of the colour array

The fixed block prefixes the same serialized colour vector twice.
Its cost is linear in the number of raw marks.
-/

namespace GI.RAM.WindowInput

open Window

def colourBits (xs : Bits) := tagged 10 numeral (marks xs)

theorem colourBits_length (xs : Bits) : (colourBits xs).length ≤ 17*xs.length + 11 := by
  have hb := stream_bound numeral (marks xs) 5 (by
    intro n hn
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hn)
    exact (numeral_bound b.toNat).trans (by have := b.toNat_le; omega))
  rw [marks_length] at hb
  rw [colourBits,joined,List.length_append,Codec.nat_length]
  exact Nat.add_le_add_right hb _

def duplicate := Program.seq (copy 14 1 16) moveRow

theorem duplicate_run (xs : Bits) (s : State) (h : s.reg 14 = xs) (h₁₆ : s.reg 16 = []) :
    RunsTo duplicate s ((s.set 14 []).set 1 (xs ++ (xs ++ s.reg 1))) (23*xs.length+7) := by
  have hc := copy_exec s (show 14 ≠ 1 by decide) (show 14 ≠ 16 by decide) (by decide) h₁₆
  rw [h] at hc
  have he := hc.within.seq (moveRow_run _ xs (by simp [h]) (by simp [h₁₆]))
  rw [State.set_here,State.swap_set _ (show 1 ≠ 14 by decide),State.set_set] at he
  exact he.mono (by omega)

def encodeColours := Program.seq (.seq (nilTag 14) markLoop) duplicate

theorem encodeColours_run (xs w : Bits) (s : State) (h : s.reg 0 = xs ++ w)
    (hc : s.reg 17 = ones xs.length) (h₁₄ : s.reg 14 = []) (h₁₆ : s.reg 16 = []) :
    RunsTo encodeColours s (((s.set 0 w).set 17 []).set 1
      (colourBits xs ++ (colourBits xs ++ s.reg 1))) (440*(xs.length+1)) := by
  have hm := (nilTag_run 14 s).seq (markLoop_run xs w _ (by simp [h]) (by simp [hc]))
  simp (disch := decide) only [set_order,State.set_set,State.set_here,h₁₄,List.append_nil,
    ← joined] at hm
  have he := hm.seq (duplicate_run (colourBits xs) _ (by simp [colourBits]) (by simp [h₁₆]))
  simp (disch := decide) only [State.set_other,State.swap_set _ (show 17 ≠ 14 by decide),
    State.set_set] at he
  rw [State.set_eq _ (show (s.set 0 w).reg 14 = [] from h₁₄)] at he
  exact he.mono (by have := colourBits_length xs; omega)

end GI.RAM.WindowInput
