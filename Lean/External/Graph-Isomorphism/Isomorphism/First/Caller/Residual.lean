module

public import Isomorphism.First.Link
public import GIMachine.First.Preamble

@[expose] public section

/-!
# The local caller after graph-to-table conversion

The free register bank is chosen once for an interface. The residual
block sees only the exact table packet, plus registers already present
at the graph port. The output format is a parameter so that returning
only the faithful coordinates can be treated separately.
-/

namespace GI.Graph.FirstPlans

open GI.RAM GI.Tables

structure Bank (ctx : Interface) where
  start : ℕ
  slot : ctx.slot < start
  empty : ∀ {d : ℕ} {s : State}, ctx.prepared d s → ∀ i, start ≤ i → s.reg i = []

abbrev Format := ∀ w : Payload, w.Items → Bits

def projected (w : Payload) (xs : w.Items) : Bits :=
  w.headerColumns ++ (Codec.permutation w.p).list.put (xs.map Prod.fst)

structure Residual (ctx inner : Interface) {r : Rates} (T : ∀ d, 5 ≤ d → Reduction r d)
    (out : Format) where
  code : Block
  A : ℕ
  k : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
      (g : Answers d), Valid g →
    let D := w.firstPlan h hf (T d hd)
    ∃ xs : w.Items, xs.Perm (w.ambient (D.run g)) ∧
      ∀ s, ctx.prepared d s → s.reg ctx.slot = w.encode →
        ∃ n, Block.Eval (port inner g) code
          (s.set ctx.slot ((w.firstTable h hf).packet (w.firstBase h hf)).encode)
          (s.set ctx.slot (out w xs)) n (D.requests g) ∧
          n ≤ A * (w.encode.length + 2 + d + D.localCost g)^k

abbrev TableCaller (ctx inner : Interface) {r : Rates} (T : ∀ d, 5 ≤ d → Reduction r d) :=
  Residual ctx inner T Payload.output

abbrev ProjectedCaller (ctx inner : Interface) {r : Rates} (T : ∀ d, 5 ≤ d → Reduction r d) :=
  Residual ctx inner T projected

end GI.Graph.FirstPlans
