module

public import GIMachine.First.Affine.Request

@[expose] public section

/-!
# Forming a scale request on the actual caller registers

The first factor certifies the affine branch but is not needed to
compute the radical. The program skips that counted list, extracts
the image from the adjusted table and retains this table verbatim.
The scale exponent is written before the uncapped power operation.
-/

noncomputable section

namespace GI.RAM.First.Affine

open Formula GI.Tables

structure Front where
  d : ℕ
  original : Bits
  table : Packet
  first : List (Faithful.Perm table.rows)

namespace Front

variable (p : Front)

def input :=
  (Codec.nat.put p.table.rows ++ (Codec.permutation p.table.rows).list.put p.first) ++
    p.table.encode

def output :=
  Codec.nat.put ((Scales.mk p.d).r ^ 2) ++ (Codec.nat.put p.d ++
    (Codec.nat.put (16 + p.original.length) ++
      (Codec.nat.put p.table.rows ++
        ((Codec.permutation p.table.rows).list.put (compressGenerators (Image.generators p.table)) ++
          p.table.encode))))

def ports : Context Front := ⟨Option Bool, fun i p => match i with
  | none => p.input
  | some false => Codec.nat.put p.d
  | some true => p.original⟩

def loc (deg : ℕ) : Option Bool → ℕ
  | none => 0
  | some false => 26
  | some true => 30+deg

theorem source : Word ports input := Word.input ports none

theorem table_word : Word ports (fun p => p.table.encode) := by
  have b := source.headField
  have body := source.afterFields (Num.const ports 1)
  apply (body.afterFields (((b.add (Num.const _ 1)).mul body.headField).add (Num.const _ 1))).congr
  intro p
  simp only [input, List.append_assoc, field_zero, Restrict.after_one, Blocks.after_list]

theorem output_word : Word ports output := by
  have hd : Num ports d := (Word.input ports (some false)).headField.congr
    (fun p => by simpa [ports] using field_zero p.d [])
  have hn := (Num.const ports 16).add (Word.input ports (some true)).length
  have hb := Restrict.rows_num table_word
  have gs := Image.compressed_word hb (Image.rows_word table_word)
  exact (Cap.square hd).put.append (hd.put.append (hn.put.append
    (hb.put.append (gs.append table_word))))

structure Routine (deg : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (p : Front) (s : State) (n : ℕ), high (deg+13) s →
    s.reg 26 = Codec.nat.put p.d → s.reg (30+deg) = p.original → s.reg 0 = p.input →
    p.d+1 ≤ n → p.original.length ≤ n → p.input.length ≤ n →
      RunsTo code s (s.set 0 p.output) (A * (n+1)^b)

def build (deg : ℕ) : Routine deg := Classical.choice (by
  have hl : ∀ i, loc deg i < 30+(deg+13) := by
    rintro (_ | (_ | _)) <;> simp only [loc] <;> omega
  obtain ⟨P,_,⟨A,b,price⟩,run⟩ := output_word.assign (loc deg) hl
    (show 0 < 30+(deg+13) by omega)
  refine ⟨P,A,b,?_⟩
  intro p s n hh hd ht hw hd' ht' hw'
  refine (run s p n ?_ ?_ (hw ▸ hw') hh).mono (price n)
  · rintro (_ | (_ | _))
    · exact hw
    · exact hd
    · exact ht
  · rintro (_ | (_ | _))
    · exact hw'
    · simpa only [ports,Codec.nat_length] using hd'
    · exact ht')

end Front
end GI.RAM.First.Affine
