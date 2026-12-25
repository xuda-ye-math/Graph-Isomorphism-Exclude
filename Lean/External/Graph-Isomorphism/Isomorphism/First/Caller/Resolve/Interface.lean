module

public import Isomorphism.First.Caller.Resolve.Wires
public import Isomorphism.First.Caller.Kernel

@[expose] public section

/-!
# The table kernel before faithful request compression

The code sees an ordinary table. Every query supplies the numbered
wreath action with three uncompressed generator lists. The returned
coset uses the same numbering. The cost estimate pays for the local
table work and the volume of each numbered request.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Resolve

open GI.RAM GI.Tables GI.Graph.FirstPlans.Alternative

variable {d : ℕ} {r : Rates} (w : Payload) (h : GammaHat d w.baseGroup)
  (hf : w.FaithfulFirst) (q : w.FirstTask h hf r)

def child := q.val.problem.input (addAuxiliary (w.firstBase h hf) q.val.extra)

def raw := q.val.problem.raw (addAuxiliary (w.firstBase h hf) q.val.extra)

def volume := q.val.problem.volume (addAuxiliary (w.firstBase h hf) q.val.extra)

def response (a : q.val.Reply) :=
  q.val.problem.response (addAuxiliary (w.firstBase h hf) q.val.extra) a

def rawPort (k : ℕ) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (q : w.FirstTask h hf r) (s t : State) : Prop :=
  (Direct.inner k).prepared d s ∧ s.reg 0 = raw w h hf q ∧
    t = s.set 0 (response w h hf q (f q))

structure RawKernel (deg k : ℕ) {r : Rates} (T : ∀ d, 5 ≤ d → Reduction r d) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
      (f : w.FirstReplies h hf r), (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    let D := (T d hd).expand (w.firstBase h hf) (w.firstTable h hf)
    let bits := ((w.firstTable h hf).packet (w.firstBase h hf)).encode
    ∃ ys : List (Window.Table w.p), ys.Perm ((w.ambient (D.run f)).map Prod.fst) ∧
      ∀ s, (localPort deg).prepared d s → s.reg 0 = bits →
        ∃ n, Block.Eval (rawPort k w h hf f) code s
          (s.set 0 ((Codec.permutation w.p).list.put ys)) n (D.requests f) ∧
          n ≤ A * (bits.length + 2 + d + D.localCost f +
            ((D.requests f).map (volume w h hf)).sum)^b

end GI.Graph.FirstPlans.Frame.Resolve
