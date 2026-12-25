module

public import GIMachine.First.Quartic.Radical.Request

@[expose] public section

/-!
# The front of the table preparation program

Read the adjusted packet from register zero and leave both the original
packet and the degree intact. The power loop takes the actual square of
the degree as its exponent.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Request

open Formula

def incoming (y : Request) := y.table.encode

def fields : Context Request := ⟨Option Bool, fun i p => match i with
  | none => p.incoming
  | some false => Codec.nat.put p.d
  | some true => p.original⟩

def loc (deg : ℕ) : Option Bool → ℕ
  | none => 0
  | some false => 26
  | some true => 30+deg

theorem start_word : Word fields start := by
  have hd : Num fields d := (Word.input fields (some false)).headField.congr
    (fun p => by simpa [fields] using field_zero p.d [])
  have hn : Num fields (fun p => p.x.N) :=
    ((Num.const fields 16).add (Word.input fields (some true)).length).congr
      (fun p => p.measure.symm)
  exact (Cap.fixed_power hd 2).put.append
    (hd.put.append (hn.put.append (Word.input fields none)))

theorem input_length (y : Request) :
    y.input.length = GI.Quartic.requestScale y.d + y.original.length +
      y.d + y.table.encode.length + 19 := by
  simp only [input,body,List.length_append,Codec.nat_length,measure]
  omega

structure Front (deg : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (p : Request) (s : State), high (deg+13) s →
    s.reg 26 = Codec.nat.put p.d → s.reg (30+deg) = p.original → s.reg 0 = p.table.encode →
    RunsTo code s (s.set 0 p.start) (A * (p.input.length+1)^b)

def front (deg : ℕ) : Front deg := Classical.choice (by
  have hl : ∀ i, loc deg i < 30+(deg+13) := by
    rintro (_ | (_ | _)) <;> simp only [loc] <;> omega
  obtain ⟨P,_,⟨A,b,price⟩,run⟩ := start_word.assign (loc deg) hl
    (show 0 < 30+(deg+13) by omega)
  refine ⟨P,A,b,?_⟩
  intro p s hh hd ht hw
  have len := input_length p
  refine (run s p p.input.length ?_ ?_ ?_ hh).mono (price _)
  · rintro (_ | (_ | _))
    · exact hw
    · exact hd
    · exact ht
  · rintro (_ | (_ | _)) <;> simp only [fields,incoming,Codec.nat_length] <;> omega
  · rw [hw]
    omega)

end GI.RAM.First.Quartic.Request
