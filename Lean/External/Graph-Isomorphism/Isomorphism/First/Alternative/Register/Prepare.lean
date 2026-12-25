module

public import Isomorphism.First.Alternative.Register.Scan
public import GIMachine.Driver.Frames

@[expose] public section

/-!
# Reading a finite frame packet

The record contains the slot count and permutation degree followed
by two self-delimiting words. These are the numbered ownership table
and the two original generator lists. All fields are parsed on bits.
-/

namespace GI.RAM.FrameTable

open Driver

variable {n m N : ℕ} (o : Fin n → Fin m) (ps rs : List (Window.Table n))

def input : Bits :=
  Codec.nat.put m ++ (Codec.nat.put n ++ (frame (owners o) ++ frame (packet ps rs)))

theorem input_size :
    (input o ps rs).length = m + n + 2*(owners o).length + 2*(packet ps rs).length + 4 := by
  simp only [input, List.length_append, Codec.nat_length, frame_length]
  omega

def ready (s : State) := ∀ i, 1 ≤ i → i ≤ 19 → s.reg i = []

def loaded (s : State) :=
  (((((s.set 0 []).set 8 (owners o)).set 11 (ones n)).set 15 (ones m)).set 16
    (packet ps rs)).set 17 (ones m)

def prepare : Program :=
  .seq (readUnary 0 17) (.seq (readUnary 0 11) (.seq (copy 17 15 4)
    (.seq (restore 8 0 4) (restore 16 0 4))))

variable (s : State) (hs : ready s)
include hs

theorem prepare_run (hi : s.reg 0 = input o ps rs) :
    RunsTo prepare s (loaded o ps rs s) (80*(input o ps rs).length) := by
  have h₄ := hs 4 (by decide) (by decide)
  have h₈ := hs 8 (by decide) (by decide)
  have h₁₁ := hs 11 (by decide) (by decide)
  have h₁₅ := hs 15 (by decide) (by decide)
  have h₁₆ := hs 16 (by decide) (by decide)
  have h₁₇ := hs 17 (by decide) (by decide)
  rw [input] at hi
  have hm := readUnary_exec s (show 0 ≠ 17 by decide) m _ hi
  rw [h₁₇,List.append_nil] at hm
  let rest := frame (owners o) ++ frame (packet ps rs)
  have hn := readUnary_exec ((s.set 0 (Codec.nat.put n ++ rest)).set 17 (ones m))
    (show 0 ≠ 11 by decide) n rest (by simp)
  rw [State.set_other _ (show 11 ≠ 17 by decide), State.set_other _ (show 11 ≠ 0 by decide),
    h₁₁,List.append_nil] at hn
  let t := (((s.set 0 (Codec.nat.put n ++ rest)).set 17 (ones m)).set 0 rest).set 11 (ones n)
  have hc := copy_exec t (show 17 ≠ 15 by decide) (show 17 ≠ 4 by decide) (by decide) h₄
  rw [show t.reg 17 = ones m by simp [t], show t.reg 15 = [] from h₁₅, List.append_nil,
    ones_length] at hc
  have ho := restore_exec (t.set 15 (ones m)) (show 8 ≠ 0 by decide) (show 8 ≠ 4 by decide)
    (by decide) (owners o) (frame (packet ps rs)) h₈ h₄ (by simp [t,rest])
  have hr := restore_exec (((t.set 15 (ones m)).set 8 (owners o)).set 0
    (frame (packet ps rs))) (show 16 ≠ 0 by decide) (show 16 ≠ 4 by decide)
    (by decide) (packet ps rs) [] h₁₆ h₄ (by simp)
  have he := hm.within.seq (hn.within.seq (hc.within.seq (ho.within.seq hr.within)))
  simp (disch := decide) only [t, rest, Window.set_order, State.set_set] at he
  rw [input_size]
  apply he.mono
  omega

theorem loaded_bank : Bank o ps rs (input o ps rs).length (loaded o ps rs s) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi h₈ h₁₁ h₁₅ h₁₆ h₁₇
    by_cases hj : i = 0
    · subst i
      simp [loaded]
    · simp only [loaded, State.set_other _ h₁₇, State.set_other _ h₁₆, State.set_other _ h₁₅,
        State.set_other _ h₁₁, State.set_other _ h₈, State.set_other _ hj]
      exact hs _ (by omega) (by omega)
  · simp [loaded]
  · simp [loaded]
  · simp [loaded]
  all_goals rw [input_size]; omega

end GI.RAM.FrameTable
