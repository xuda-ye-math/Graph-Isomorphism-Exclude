module

public import GIMachine.First.Request.Fields
public import GIMachine.First.Request.Prepare

@[expose] public section

/-!
# Supplying a transporter request to the compiled Schreier solver

The two indices follow the ordinary paired header. One-based counter
values are converted back to zero-based indices by Request.start.
-/

namespace GI.RAM.First.Align

open Window WindowInput

variable {p x : ℕ} (ps : List (Table p × Table x)) (i j : Fin x)

def indices := Codec.nat.put (i.val+1) ++ Codec.nat.put (j.val+1)

def request := Request.header ps ++ indices i j

def count := Program.seq (readUnary 0 8) (readUnary 0 2)

def counted (s : State) := (s.set 2 (ones (j.val+1))).set 8 (ones (i.val+1))

theorem count_run (s : State) (h₀ : s.reg 0 = []) (h₂ : s.reg 2 = []) (h₈ : s.reg 8 = []) :
    RunsTo count (s.set 0 (indices i j)) (counted i j s) (8*x+7) := by
  have a := readUnary_exec (s.set 0 (indices i j)) (show 0 ≠ 8 by decide)
    (i.val+1) (Codec.nat.put (j.val+1)) (State.set_here ..)
  have h := a.seq (readUnary_exec _ (show 0 ≠ 2 by decide)
    (j.val+1) [] (by simp))
  simp (disch := decide) only [State.set_other,set_order,State.set_set,State.set_eq _ h₀,
    h₂,h₈,List.append_nil] at h
  exact h.within.mono (by omega)

def prepare := Program.seq Request.extract count

def setup (s : State) := counted i j (Request.fixed ps s)

theorem prepare_run (s : State) (hl : low s) :
    RunsTo prepare (s.set 0 (request ps i j)) (setup ps i j s)
      (1 + 1800*(p+x+1)^4*(ps.length+1) + (8*x+7)) := by
  have he : emptyList s := by
    unfold emptyList emptyTable emptyDigits emptySearch
    repeat' first | exact hl _ (by decide) | constructor
  have h := Request.extract_run ps (indices i j) (s.set 0 (request ps i j)) (State.set_here ..)
    he (hl 25 (by decide)) (hl 26 (by decide)) (hl 27 (by decide))
  rw [State.set_set] at h
  have a := count_run i j (Request.fixed ps s) (hl 0 (by decide)) (hl 2 (by decide))
    (hl 8 (by decide))
  rw [Request.fixed,State.swap_set _ (show 27 ≠ 0 by decide),State.swap_set _
    (show 26 ≠ 0 by decide),State.swap_set _ (show 25 ≠ 0 by decide)] at a
  exact h.seq a

end GI.RAM.First.Align
