module

public import GIMachine.First.Cap.Program

@[expose] public section

/-!
# A threshold header from the saved original table

Register one holds an image description. The degree and the original
table are read-only inputs. After the size prefix has been attached,
the same cap program can compute any fixed split threshold.
-/

noncomputable section

namespace GI.RAM.First.Cap

open Formula

structure Header (deg : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (d : ℕ) (t v : Bits) (s : State), high (deg+13) s →
    s.reg 26 = Codec.nat.put d → s.reg (30+deg) = t → s.reg 1 = v →
    let x : Data := ⟨d,16+t.length,v⟩
    RunsTo code s (s.set 1 x.query) (A * (x.query.length + 1)^b)

namespace Header

def ports : Context (Bits × Bits × Bits) :=
  ⟨Option Bool, fun i y => match i with
    | none => y.1
    | some false => y.2.1
    | some true => y.2.2⟩

def loc (deg : ℕ) : Option Bool → ℕ
  | none => 26
  | some false => 30+deg
  | some true => 1

def result (z : Bits × Bits × Bits) := z.1 ++ (Codec.nat.put (16+z.2.1.length) ++ z.2.2)

theorem output_word : Word ports result :=
  (Word.input ports none).append
    (((Num.const _ 16).add (Word.input ports (some false)).length).put.append
      (Word.input ports (some true)))

def build (deg : ℕ) : Header deg := Classical.choice (by
  have small : ∀ i, loc deg i < 30+(deg+13) := by
    rintro (_ | (_ | _)) <;> simp only [loc] <;> omega
  obtain ⟨p,_,⟨A,b,price⟩,run⟩ := output_word.assign (loc deg) small
    (show 1 < 30+(deg+13) by omega)
  refine ⟨p,A,b,?_⟩
  intro d t v s hh hd ht hv x
  have hn : d+1+t.length+v.length ≤ x.query.length := by
    simp only [x,Data.query,Data.suffix,List.length_append,Codec.nat_length]
    omega
  refine (run s (Codec.nat.put d,t,v) x.query.length ?_ ?_ ?_ hh).mono (price _)
  · rintro (_ | (_ | _))
    · exact hd
    · exact ht
    · exact hv
  · rintro (_ | (_ | _)) <;> simp only [ports,Codec.nat_length] <;> omega
  · rw [hv]
    omega)

end Header
end GI.RAM.First.Cap
