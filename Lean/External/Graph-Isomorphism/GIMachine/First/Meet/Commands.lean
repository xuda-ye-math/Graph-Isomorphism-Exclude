module

public import GIMachine.First.Meet.Prices
public import GIMachine.Link

@[expose] public section

/-!
# Compiling and linking the local word operations

The three expressions use scratch registers starting at 34 + deg.
The compacting routine starts at the same boundary. Registers below
it are preserved except for the designated input and result slot.
-/

noncomputable section

namespace GI.RAM.First.Meet

open Formula

variable {deg : ℕ}

structure Command (deg dst : ℕ) (f : Bits × Bits → Bits) where
  code : Program
  fee : ℕ → ℕ
  poly : Poly fee
  run : ∀ (s : State) (n : ℕ), (s.reg dst).length ≤ n → (s.reg (30+deg)).length ≤ n →
    (∀ i, 34+deg ≤ i → s.reg i = []) →
    RunsTo code s (s.set dst (f (s.reg dst,s.reg (30+deg)))) (fee n)

def compile {dst : ℕ} (hd : dst < 34+deg) {f : Bits × Bits → Bits} (h : Word two f) :
    Command deg dst f :=
  let code := h.assign₂ hd (table := 30+deg) (by omega)
  let proof := code.choose_spec
  ⟨code.choose,proof.choose,proof.choose_spec.1,proof.choose_spec.2⟩

structure Engine (deg : ℕ) where
  pack : Command deg 0 (fun z => ask z.1 z.2)
  project : Command deg 0 (fun z => recover z.1 z.2)
  size : Command deg 7 (fun z => ones (field z.2 0))

def engine (deg : ℕ) : Engine deg :=
  ⟨compile (by omega) ask_word, compile (by omega) recover_word,
    compile (by omega) Word.snd.headField.ones⟩

def move : Program := .seq (transfer 1 2) (transfer 2 0)

theorem move_exec (s : State) (w : Bits) (h₀ : s.reg 0 = []) (h₁ : s.reg 1 = [])
    (h₂ : s.reg 2 = []) :
    Executes move (s.set 1 w) (s.set 0 w) (10*w.length+3) := by
  have a := transfer_exec (s.set 1 w) (show 1 ≠ 2 by decide) w rfl
  rw [State.set_set,s.set_eq h₁,State.set_other _ (show 2 ≠ 1 by decide),h₂,
    List.append_nil] at a
  have b := transfer_exec (s.set 2 w.reverse) (show 2 ≠ 0 by decide) w.reverse rfl
  rw [State.set_set,s.set_eq h₂,List.reverse_reverse,State.set_other _ (show 0 ≠ 2 by decide),h₀,
    List.append_nil,List.length_reverse] at b
  rw [show 10*w.length+3 = 1+(5*w.length+1)+(5*w.length+1) by omega]
  exact a.seq b

namespace Engine

variable (E : Engine deg)

def finish : Program :=
  .seq E.project.code (.seq E.size.code (.seq (Window.Compact.program (deg+9)) move))

def success : Block :=
  .seq (.basic (.op (.pop 0))) (.seq .call (.basic E.finish))

def code : Block :=
  .seq (.basic E.pack.code) (.branch (.top 0) E.success (.basic .skip))

def finishFee (n : ℕ) :=
  E.project.fee (allowance n) + E.size.fee (allowance n) + 11 * finishPrice deg n + 6

def price (n : ℕ) := E.pack.fee (allowance n) + E.finishFee n + 5

theorem price_poly : Poly E.price := by
  have a := E.project.poly.comp allowance_poly
  have b := E.size.poly.comp allowance_poly
  have c := (Poly.const 11).mul (finishPrice_poly deg)
  have all := ((a.add b).add c).add (Poly.const 6)
  exact ((E.pack.poly.comp allowance_poly).add all).add (Poly.const 5)

theorem price_bound :
    ∃ A k : ℕ, ∀ n, 0 < n → E.price n ≤ A*n^k := by
  obtain ⟨A,k,h⟩ := E.price_poly
  refine ⟨A*2^k,k,fun n hn => (h n).trans ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) k)

end Engine

end GI.RAM.First.Meet
