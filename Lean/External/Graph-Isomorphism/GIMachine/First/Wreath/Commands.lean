module

public import GIMachine.First.Wreath.Prices

@[expose] public section

/-!
# The matched-block program and its local charges

Register 28 carries only the two degrees across the call. The scratch
area starts at register 42 + deg. The final compression is identical
to the one-block operation, with a larger upper bound on list length.
-/

noncomputable section

namespace GI.RAM.First.Blocks

open Formula

structure Command (deg dst input : ℕ) (f : Bits × Bits → Bits) where
  code : Program
  fee : ℕ → ℕ
  poly : Poly fee
  run : ∀ (s : State) (n : ℕ), (s.reg dst).length ≤ n → (s.reg input).length ≤ n →
    (∀ i, 42+deg ≤ i → s.reg i = []) →
    RunsTo code s (s.set dst (f (s.reg dst,s.reg input))) (fee n)

def compile {deg dst input : ℕ} (hd : dst < 42+deg) (hi : input < 42+deg)
    {f : Bits × Bits → Bits} (h : Word two f) : Command deg dst input f :=
  let p := h.assign₂ hd hi
  let price := p.choose_spec
  ⟨p.choose,price.choose,price.choose_spec.1,price.choose_spec.2⟩

structure Engine (deg : ℕ) where
  keep : Command deg 28 0 (fun z => save z.2)
  pack : Command deg 0 28 (fun z => ask z.1)
  project : Command deg 0 28 (fun z => recover (field z.2 0) (field z.2 1) z.1)
  size : Command deg 7 28 (fun z => ones (field z.2 0))

def engine (deg : ℕ) : Engine deg :=
  ⟨compile (by omega) (by omega) save_word,compile (by omega) (by omega) ask_word,
    compile (by omega) (by omega) recover_word,compile (by omega) (by omega) Word.snd.headField.ones⟩

namespace Engine

variable {deg : ℕ} (E : Engine deg)

def prepare : Program := .seq E.keep.code E.pack.code

def finish : Program :=
  .seq E.project.code (.seq E.size.code
    (.seq (.seq (Window.Compact.program (deg+17)) Meet.move) (clear 28)))

def code : Block := .seq (.basic E.prepare) (.seq .call (.basic E.finish))

def prepareFee (n : ℕ) := E.keep.fee (allowance n) + E.pack.fee (allowance n) + 1

def finishFee (n : ℕ) :=
  E.project.fee (allowance n) + E.size.fee (allowance n) +
    11 * Meet.finishPrice (deg+8) n + 2 * allowance n + 12

def price (n : ℕ) := E.prepareFee n + E.finishFee n + 4

theorem price_poly : Poly E.price := by
  have a := E.keep.poly.comp allowance_poly
  have b := E.pack.poly.comp allowance_poly
  have c := E.project.poly.comp allowance_poly
  have d := E.size.poly.comp allowance_poly
  have e := (Poly.const 11).mul (Meet.finishPrice_poly (deg+8))
  have f := (Poly.const 2).mul allowance_poly
  have start := (a.add b).add (Poly.const 1)
  have endFee := (((c.add d).add e).add f).add (Poly.const 12)
  exact (start.add endFee).add (Poly.const 4)

theorem price_bound : ∃ A k : ℕ, ∀ n, 0 < n → E.price n ≤ A*n^k := by
  obtain ⟨A,k,h⟩ := E.price_poly
  refine ⟨A*2^k,k,fun n hn => (h n).trans ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) k)

end Engine

end GI.RAM.First.Blocks
