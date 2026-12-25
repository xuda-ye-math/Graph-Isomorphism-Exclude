module

public import Isomorphism.First.Quartic.Projection.Cap

@[expose] public section

/-!
# Prepending the scale exponent without reading the payload

A one-input formula reads register 26. Its destination is register
zero, where the old value is an opaque suffix. In particular the
runtime bound does not depend on the length of this suffix.
-/

namespace GI.Quartic.Large.Linear.Engine.Startup

open GI.RAM GI.RAM.Formula

def field : Context ℕ := ⟨Unit,fun _ d => Codec.nat.put d⟩

theorem exponent_word :
    Word field (fun d => Codec.nat.put (d * loglogUp d)) := by
  have hd : Word field (fun d => Codec.nat.put d) := Word.input field ()
  have hn : Num field (fun d => d) := hd.headField.congr fun d => by
    simpa only [List.append_nil] using field_zero d []
  have hl := (Num.const field 1).add (QuarticProjection.floorLog
    ((Num.const field 1).add (QuarticProjection.floorLog (hn.add (Num.const field 4)))))
  exact (hn.mul hl).put

theorem prepare (k : ℕ) :
    ∃ (p : Program) (A b : ℕ), ∀ (d : ℕ) (s : State), s.reg 26 = Codec.nat.put d →
      (∀ i, 32+k ≤ i → s.reg i = []) →
      RunsTo p s (s.set 0 (Codec.nat.put (d * loglogUp d) ++ s.reg 0)) (A * (d+2)^b) := by
  obtain ⟨p,A,b,h⟩ := exponent_word.compile (fun _ => 26) 0 (32+k)
    (fun _ => by omega) (by omega) (fun _ => by decide)
  refine ⟨p,A,b,fun d s hs free => h s d (d+1) (fun _ => hs) ?_ free⟩
  intro i
  exact (Codec.nat_length d).le

end GI.Quartic.Large.Linear.Engine.Startup
