module

public import GIMachine.First.Align.Raw
public import GIMachine.First.Cap.Program

@[expose] public section

/-!
# The registers visible before an aligned block is dispatched

The aligned word is in register zero. The first table and the recorded
degree belong to the outer caller. A formula may overwrite zero or write
a fresh word in register one while preserving the old aligned word.
-/

noncomputable section

namespace GI.RAM.First.Cap

open Formula

structure Host where
  d : ℕ
  table : Bits
  s : ℕ
  q : ℕ
  raw : Blocks.Raw s q

namespace Host

variable (x : Host)

def ports : Context Host :=
  ⟨Option Bool, fun i y => match i with
    | none => y.raw.encode
    | some false => Codec.nat.put y.d
    | some true => y.table⟩

def loc (deg : ℕ) : Option Bool → ℕ
  | none => 0
  | some false => 26
  | some true => 30+deg

def width := x.raw.encode.length + x.d + x.table.length + 1

def ready (deg : ℕ) (u : State) :=
  u.reg 0 = x.raw.encode ∧ u.reg 26 = Codec.nat.put x.d ∧
    u.reg (30+deg) = x.table ∧ u.reg 1 = [] ∧ high (deg+12) u

structure Action (deg dst : ℕ) (f : Host → Bits) where
  program : Program
  A : ℕ
  b : ℕ
  run : ∀ x u, ready x deg u →
    RunsTo program u (u.set dst (f x)) (A * (x.width+1)^b)

def compile (deg dst : ℕ) {f : Host → Bits} (h : Word ports f) (hd : dst ≤ 1) :
    Action deg dst f := Classical.choice (by
  have small : ∀ i, loc deg i < 30+(deg+12) := by
    rintro (_ | (_ | _)) <;> simp only [loc] <;> omega
  obtain ⟨p,b,⟨A,e,price⟩,run⟩ := h.assign (loc deg) small (show dst < 30+(deg+12) by omega)
  refine ⟨p,A,e,?_⟩
  rintro y u ⟨h₀,h₂₆,ht,h₁,hh⟩
  refine (run u y y.width ?_ ?_ ?_ hh).mono (price _)
  · rintro (_ | (_ | _))
    · exact h₀
    · exact h₂₆
    · exact ht
  · rintro (_ | (_ | _)) <;> simp only [ports,width,Codec.nat_length] <;> omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
    · rw [h₀,width]
      omega
    · rw [h₁,List.length_nil]
      exact Nat.zero_le _)

def flag := decide (x.q ≤ x.d) :: x.raw.encode

theorem raw_word : Word ports (fun y => y.raw.encode) := Word.input ports none

theorem d_word : Word ports (fun y => Codec.nat.put y.d) := Word.input ports (some false)

theorem table_word : Word ports table := Word.input ports (some true)

theorem flag_word : Word ports flag := by
  have hq : Num ports q := (raw_word.field (Num.const _ 1)).congr
    (fun y => by rw [Blocks.Raw.encode,field_succ,field_zero])
  have hd : Num ports d := d_word.headField.congr
    (fun y => by simpa using field_zero y.d [])
  apply ((Word.iteLe hq hd (Word.const _ [true]) (Word.const _ [false])).append raw_word).congr
  intro y
  by_cases h : y.q ≤ y.d <;> simp [flag,h]

def probe (deg : ℕ) := compile deg 0 flag_word (by decide)

end Host
end GI.RAM.First.Cap
