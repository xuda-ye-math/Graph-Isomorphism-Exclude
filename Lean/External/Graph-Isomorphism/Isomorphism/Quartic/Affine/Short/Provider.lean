module

public import Isomorphism.Quartic.Affine.Short.Routine
public import GIReduce.Bound.Quartic.Inflation.Classified

@[expose] public section

/-!
# The short-intersection service for the classified projection

The projection uses the same verified binary string algorithm. Neither
the code nor the price of this service requires classification data.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine
open GI.Quartic.Inflation (capacity engine enough)
open GI.RAM.QuarticProjection (Clean)

theorem intersections (i b : ℕ) : Intersections i b engine :=
  ShortDomain.concrete i b

theorem intersection_program (k i b : ℕ) :
    ∃ (p : Program) (C e : ℕ), ∀ (z : Intersection b) (s : State),
      s.reg 26 = Codec.nat.put z.d → Clean k s →
      RunsTo p (s.set 0 z.input) (s.set 0 (z.output engine))
        (C * (max (capacity z.d i z.N) z.input.length)^e) := by
  obtain ⟨p,f,hf,h⟩ := Routine.run (intersections i b) k
  obtain ⟨C,e,hce⟩ := GI.RAM.QuarticProjection.Inflation.Walk.priced hf
  refine ⟨p,C,e,fun z s hd hs => ?_⟩
  apply (h z _ (le_max_left _ _) (le_max_right _ _) s hd hs).mono
  exact hce _ (((by decide : 1 ≤ 16).trans (enough (d := z.d) i z.hN)).trans (le_max_left _ _))

universe v

theorem short {ι : Type v} {d N n : ι → ℕ} (i b : ℕ)
    (s t : ∀ a, GeneratorCoset (Perm (n a)))
    (hd : ∀ a, 5 ≤ d a) (hN : ∀ a, 16 ≤ N a)
    (hn : ∀ a, n a ≤ (Scales.mk (d a + Nat.clog 2 (N a))).P ^ b) :
    Routine d (fun a => capacity (d a) i (N a))
      (fun a => Codec.nat.put (n a) ++ ((Payload.cosetCodec (n a)).put (s a) ++
        (Payload.cosetCodec (n a)).put (t a)))
      (fun a => Meet.tag (Short.run (s a) (t a) engine).1) :=
  Intersections.short (intersections i b) s t hd hN hn

end GI.RAM.First.Quartic.Inflation.Affine.Descent
