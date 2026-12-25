module

public import GIMachine.First.Request.Prepare

@[expose] public section

/-!
# Preparing a list of first-coordinate lifts

The graph header and the projected generator list are the only input.
The former gives both degrees and the correlated generators. The
latter is converted to full permutation data using the first degree.
-/

namespace GI.RAM.First.Return

open Window WindowInput

def attach := Program.seq (transfer 27 29) (transfer 29 1)

theorem attach_run (s : State) (u : Bits) (h₂₇ : s.reg 27 = []) (h₂₉ : s.reg 29 = []) :
    RunsTo attach (s.set 27 u) (s.set 1 (u ++ s.reg 1)) (10*u.length+3) := by
  have hr := (transfer_exec (s.set 27 u) (show 27 ≠ 29 by decide) u (State.set_here ..)).seq
    (transfer_exec _ (show 29 ≠ 1 by decide) u.reverse (by simp [h₂₉]))
  simp (disch := decide) only [State.set_set,State.set_other,State.set_eq _ h₂₇,State.set_eq _ h₂₉,
    h₂₉,List.append_nil,List.length_reverse,List.reverse_reverse] at hr
  exact hr.within.mono (by omega)

def erase := Program.seq (clear 26) (clear 25)

theorem erase_run (s : State) (p x : ℕ) (h₂₅ : s.reg 25 = []) (h₂₆ : s.reg 26 = []) :
    RunsTo erase ((s.set 25 (ones x)).set 26 (ones p)) s (2*p+2*x+3) := by
  have hr := clear_exec ((s.set 25 (ones x)).set 26 (ones p)) 26 _ (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show (s.set 25 (ones x)).reg 26 = [] from h₂₆)] at hr
  have he := hr.seq (clear_exec _ 25 _ (State.set_here ..))
  rw [State.set_set,State.set_eq _ h₂₅,ones_length,ones_length] at he
  exact he.within.mono (by omega)

variable {p x : ℕ} (ps : List (Window.Table p × Window.Table x))

def wire (ys : List (Window.Table p × Window.Table x)) :=
  Request.args ps ++ tagged 10 both (ys.map Prod.fst)

def merge := Program.seq attach erase

theorem merge_run (s : State) (he : low s) (u : Bits) :
    RunsTo merge (Request.fixed ps (s.set 1 u)) (s.set 1 (Request.args ps ++ u))
      (10*(Request.args ps).length + 2*p+2*x+7) := by
  have hr := attach_run (((s.set 1 u).set 25 (ones x)).set 26 (ones p)) (Request.args ps)
    (he 27 (by decide)) (he 29 (by decide))
  simp (disch := decide) only [State.set_other,State.set_here] at hr
  rw [State.swap_set _ (show 26 ≠ 1 by decide),State.swap_set _ (show 25 ≠ 1 by decide),
    State.set_set] at hr
  have hx := erase_run (s.set 1 (Request.args ps ++ u)) p x (he 25 (by decide)) (he 26 (by decide))
  exact (hr.seq hx).mono (by omega)

def prepare := Program.seq (.seq Request.extract encodeList) merge

def prepareCost (p x m l : ℕ) :=
  1800*(p+x+1)^4*(m+1) + 880*(p+1)^4*l + 1000*(p+x+1)^2*(m+1) + 2*p+2*x+41

variable (ys : List (Window.Table p × Window.Table x))

def firsts := (Codec.permutation p).list.put (ys.map Prod.fst)

theorem prepare_run (s : State) (he : low s) :
    RunsTo prepare (s.set 0 (Request.header ps ++ firsts ys)) (s.set 1 (wire ps ys))
      (prepareCost p x ps.length ys.length) := by
  have hd : emptyList s := by
    unfold emptyList emptyTable emptyDigits emptySearch
    repeat' first | exact he _ (by decide) | constructor
  have hr := Request.extract_run ps (firsts ys) (s.set 0 (Request.header ps ++ firsts ys))
    (State.set_here ..) hd (he 25 (by decide)) (he 26 (by decide)) (he 27 (by decide))
  have hl := hr.seq (encodeList_run (ys.map Prod.fst) [] _ (by simp [Request.fixed,firsts]) hd)
  simp (disch := decide) only [Request.fixed,State.set_other,he 1 (by decide),List.append_nil,
    State.set_set,set_order,State.set_eq _ (he 0 (by decide)),List.length_map] at hl
  rw [State.swap_set _ (show 27 ≠ 1 by decide),State.swap_set _ (show 26 ≠ 1 by decide),
    State.swap_set _ (show 25 ≠ 1 by decide)] at hl
  refine (hl.seq (merge_run ps s he (tagged 10 both (ys.map Prod.fst)))).mono ?_
  have hb := Nat.mul_le_mul_left 10 (Request.args_length ps)
  rw [← Nat.mul_assoc 10,← Nat.mul_assoc 10,show (10:ℕ)*100=1000 by decide] at hb
  unfold prepareCost
  omega

end GI.RAM.First.Return
