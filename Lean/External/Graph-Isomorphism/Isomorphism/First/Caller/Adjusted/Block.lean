module

public import Isomorphism.First.Caller.Dispatch.Interface
public import Isomorphism.First.Caller.Adjusted.Interface

@[expose] public section

/-!
# A service on the adjusted stabilizer table

Register zero holds the numbered smaller-domain problem. The reversed
original aligned packet is saved just below the service workspace.
The returned witness belongs to the stabilizer and restores to the
specified ambient answer, with the very same ordered request log.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {r : Rates} {d a : ℕ}

structure AdjustedBlock (deg k : ℕ) (M : Orbits.Services r a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf r),
    (∀ q : w.FirstTask h hf r, q.val.Good w.p (f q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) a, x.Valid →
      let D := (M d hd).expand (w.firstBase h hf) (w.firstTable h hf) x
      ∀ s, (localPort (deg+13)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
        s.reg (42+deg) = (adjustInput x).reverse → s.reg 0 = adjustOutput x →
        ∃ z : Answer x.acting, Compact w.p z ∧ x.restore z = D.run f ∧
          LocalRun (Resolve.rawPort k w h hf f) code s
            (s.set 0 ((Faithful.Payload.cosetCodec w.p).option.put
              (z.map (GeneratorCoset.project x.scope.base.action)))) (D.requests f)
            (A * (longCost a w h hf f D (adjustInput x))^b)

end GI.Graph.FirstPlans.Frame.Layers

