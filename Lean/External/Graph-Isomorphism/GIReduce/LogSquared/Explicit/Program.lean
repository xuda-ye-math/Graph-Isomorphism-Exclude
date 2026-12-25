module

public import GIReduce.LogSquared.Explicit.Requests
public import GIReduce.Bound.Intersection.Encoding
public import GITheory.Auxiliary.SingleExponential.Coloring.Code

@[expose] public section

/-!
# Bit-level target for the three calls in the explicit transport corollary
-/

namespace GI.LogSquared.Explicit

variable {v : ℕ} {c : Cover (Fin v)}

open GI.Faithful

def ambient (c : Cover (Fin v)) (r : Reply c) : Option (GeneratorCoset (Perm v)) :=
  r.map (GeneratorCoset.project c.group.subtype)

def output (c : Cover (Fin v)) (r : Reply c) : Bits :=
  (Payload.cosetCodec v).option.put (ambient c r)

theorem output_exact (c : Cover (Fin v)) (r : Reply c) (x : Bits) :
    (Payload.cosetCodec v).option.decode x = some (ambient c r) ↔ x = output c r :=
  (Payload.cosetCodec v).option.decode_iff

def images {n : ℕ} (c : Cover (Fin v)) (ρ : RightAction c.denote (Fin n)) : Bits :=
  (Codec.permutation n).list.put
    (c.generators.map (fun g => ρ.toPerm (c.project g)))

/-- Only the action of the listed generators is in the word. The table
entries are on the cover even if its action on the rows has a kernel. -/
def body (c : Cover (Fin v)) : Request c → Bits
  | .intersection a b =>
    [false] ++ (Payload.cosetCodec v).put (a.project c.group.subtype) ++
      (Payload.cosetCodec v).put (b.project c.group.subtype)
  | .table n ρ cell _ =>
    [true,false] ++ Codec.nat.put n ++ images c ρ ++
      (((Payload.cosetCodec v).option.vector n).vector n).put (fun i j => ambient c (cell i j))
  | .strings n ρ a b =>
    let words := GI.Auxiliary.SingleExponential.Coloring.bit.list.vector n
    [true,true] ++ Codec.nat.put n ++ images c ρ ++ words.put a ++ words.put b

def input (t : ℕ) (c : Cover (Fin v)) (q : Request c) : Bits :=
  Codec.nat.put t ++ Codec.nat.put v ++
    (Codec.permutation v).list.put (c.generators.map c.group.subtype) ++
    (Codec.permutation v).list.put (c.relations.map c.group.subtype) ++ body c q

def size (t : ℕ) (c : Cover (Fin v)) (q : Request c) : ℕ :=
  max 16 (max t (max v (max q.rows (input t c q).length)))

/-- GI Corollary 24.12. Only the quotient has the composition bound.
The same RAM program and exponents serve all three tags. -/
def Bound (p : RAM.Program) (a b : ℕ) : Prop :=
  ∀ (t v : ℕ) (c : Cover (Fin v)) (q : Request c), 5 ≤ t → GammaHat t c.denote →
    ∃ r : Reply c, Complete c q.solutions r ∧
      RAM.RunsIn p (input t c q) (output c r) (LogSquaredBudget a b (size t c q) t)

def Uniform : Prop := ∃ (p : RAM.Program) (a b : ℕ), Bound p a b

theorem Bound.from_chain {p : RAM.Program} {a b t : ℕ} (h : Bound p a b)
    (q : Request c) (ht : 5 ≤ t) (chain : CompositionChain c.denote)
    (hc : CompositionChain.All (fun S _ => EmbedsSym t S) chain) :
    ∃ r : Reply c, Complete c q.solutions r ∧
      RAM.RunsIn p (input t c q) (output c r) (LogSquaredBudget a b (size t c q) t) :=
  h _ _ c q ht (chain.gammaHat_iff.mpr hc)

end GI.LogSquared.Explicit

