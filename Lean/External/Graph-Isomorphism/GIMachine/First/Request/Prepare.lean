module

public import GIMachine.First.Request.Keep

@[expose] public section

/-!
# Preparing the persistent registers for the matrix computation
-/

namespace GI.RAM.First

open Window WindowInput

def low (s : State) := ∀ i, i ≤ 29 → s.reg i = []
def high (k : ℕ) (s : State) := ∀ i, 30+k ≤ i → s.reg i = []

namespace Request

variable {p x : ℕ}

def vector (col : Fin x → ℕ) := (Codec.nat.vector x).put col

def prepared (ps : List (Window.Table p × Window.Table x)) (col : Fin x → ℕ) (s : State) :=
  ((fixed ps s).set 28 (vector col)).set 29 (header ps).reverse

def prepare := Program.seq (copy 0 28 5) (.seq extract keep)

def effort (p x m a b : ℕ) := 1800*(p+x+1)^4*(m+1) + 18*a + 35*b + 12

theorem prepare_run (ps : List (Window.Table p × Window.Table x)) (col : Fin x → ℕ)
    (s : State) (he : low s) :
    RunsTo prepare (s.set 0 (header ps ++ vector col)) (prepared ps col s)
      (effort p x ps.length (header ps).length (vector col).length) := by
  let u := (s.set 0 (header ps ++ vector col)).set 28 (header ps ++ vector col)
  have h₅ := he 5 (by decide)
  have hd : emptyList s := by
    unfold emptyList emptyTable emptyDigits emptySearch
    repeat' first | exact he _ (by decide) | constructor
  have hc := copy_exec (s.set 0 (header ps ++ vector col)) (show 0 ≠ 28 by decide)
    (show 0 ≠ 5 by decide) (by decide) (by simp [h₅])
  simp only [State.set_here,State.set_other _ (show 28 ≠ 0 by decide),he 28 (by decide),
    List.append_nil] at hc
  have hx := extract_run ps (vector col) u (by simp [u]) hd
    (he 25 (by decide)) (he 26 (by decide)) (he 27 (by decide))
  have hk := keep_run (header ps) (vector col) (fixed ps (u.set 0 (vector col)))
    (by simp [fixed]) h₅ (by simp [u,fixed]) (he 29 (by decide))
  have hr := hc.within.seq (hx.seq hk)
  simp (disch := decide) only [u,fixed,set_order,State.set_set,State.set_eq _ (he 0 (by decide)),
    List.length_append] at hr
  exact hr.mono (by unfold effort; omega)

end Request
end GI.RAM.First
