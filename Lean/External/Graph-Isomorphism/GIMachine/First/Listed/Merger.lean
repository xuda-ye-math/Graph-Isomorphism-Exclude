module

public import GIMachine.First.Request.Prepare
public import GIReduce.Table.Listed.Merge

@[expose] public section

/-!
# Bit interface of the merger for a list of alternatives

The input is the faithful degree and a counted list of projected
optional cosets. The output is one projected, recompressed answer.
The order of the successes fixes the representative and the exact
generator stream supplied to the compression program.
-/

namespace GI.RAM.First.Listed

open GI.Faithful GI.Tables

variable {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G)

def results (zs : List (Tables.Answer G)) :=
  Codec.nat.put p ++ (Payload.cosetCodec p).option.list.put
    (zs.map (fun z => z.map (GeneratorCoset.project R.action)))

def merged (zs : List (Tables.Answer G)) :=
  (Payload.cosetCodec p).option.put
    ((shrink R (GeneratorCoset.merge zs)).map (GeneratorCoset.project R.action))

structure Merger where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G) (zs : List (Tables.Answer G)),
    (∀ z ∈ zs, Compact p z) → ∀ (s : State), low s → high k s →
    RunsTo (program k) (s.set 0 (results R zs)) (s.set 0 (merged R zs)) (A k * (16+p+zs.length)^b)

end GI.RAM.First.Listed
