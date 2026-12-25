module

public import Isomorphism.Quartic.Affine.Descent.Routine
public import GIMachine.First.Meet.Formatter
public import GIReduce.Vector.Affine.Assembly.Intersection

@[expose] public section

/-!
# Two cosets on an unrestricted short permutation domain

The bound controls the domain, and the input may contain arbitrary
ordered generator lists. The two lists can therefore be compressed
after the packet is received.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine
open GI.Quartic.Inflation (capacity)

structure Intersection (b : ℕ) where
  d : ℕ
  N : ℕ
  hd : 5 ≤ d
  hN : 16 ≤ N
  n : ℕ
  s : GeneratorCoset (Perm n)
  t : GeneratorCoset (Perm n)
  hn : n ≤ (Scales.mk (d + Nat.clog 2 N)).P ^ b

namespace Intersection

variable {b : ℕ} (z : Intersection b)

def input := Codec.nat.put z.n ++ ((Payload.cosetCodec z.n).put z.s ++
  (Payload.cosetCodec z.n).put z.t)

def output (E : Short.Engine) := Meet.tag (Short.run z.s z.t E).1

end Intersection

def Intersections (i b : ℕ) (E : Short.Engine) :=
  Routine (fun z : Intersection b => z.d) (fun z => capacity z.d i z.N)
    Intersection.input (fun z => z.output E)

universe v

theorem Intersections.short {ι : Type v} {d N n : ι → ℕ} {i b : ℕ} {E : Short.Engine}
    (h : Intersections i b E) (s t : ∀ a, GeneratorCoset (Perm (n a)))
    (hd : ∀ a, 5 ≤ d a) (hN : ∀ a, 16 ≤ N a)
    (hn : ∀ a, n a ≤ (Scales.mk (d a + Nat.clog 2 (N a))).P ^ b) :
    Routine d (fun a => capacity (d a) i (N a))
      (fun a => Codec.nat.put (n a) ++ ((Payload.cosetCodec (n a)).put (s a) ++
        (Payload.cosetCodec (n a)).put (t a))) (fun a => Meet.tag (Short.run (s a) (t a) E).1) :=
  Routine.pull h (fun a => ⟨d a,N a,hd a,hN a,n a,s a,t a,hn a⟩)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
