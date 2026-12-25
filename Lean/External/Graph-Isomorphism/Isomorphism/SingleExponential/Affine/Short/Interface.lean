module

public import Isomorphism.Quartic.Affine.Short.Interface
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Two cosets on an unrestricted short permutation domain
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine
open GI.SingleExponential.Inflation (capacity)

def SingleExponentialIntersections (i b : ℕ) (E : Short.Engine) :=
  Routine (fun z : Intersection b => z.d) (fun z => capacity z.d i z.N)
    Intersection.input (fun z => z.output E)

universe v

theorem SingleExponentialIntersections.singleExponentialShort {ι : Type v} {d N n : ι → ℕ} {i b : ℕ} {E : Short.Engine}
    (h : SingleExponentialIntersections i b E) (s t : ∀ a, GeneratorCoset (Perm (n a)))
    (hd : ∀ a, 5 ≤ d a) (hN : ∀ a, 16 ≤ N a)
    (hn : ∀ a, n a ≤ (Scales.mk (d a + Nat.clog 2 (N a))).P ^ b) :
    Routine d (fun a => capacity (d a) i (N a))
      (fun a => Codec.nat.put (n a) ++ ((Payload.cosetCodec (n a)).put (s a) ++
        (Payload.cosetCodec (n a)).put (t a))) (fun a => Meet.tag (Short.run (s a) (t a) E).1) :=
  Routine.pull h (fun a => ⟨d a,N a,hd a,hN a,n a,s a,t a,hn a⟩)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
