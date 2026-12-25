module

public import Isomorphism.First.Caller.Resolve.Price

@[expose] public section

/-!
# Exact substitution of the first table's wreath calls

The outer block need only implement the original table query. Replacing
each of its calls by the same fixed adapter gives precisely the request
list of firstPlan, with the charge already present in that plan.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Resolve

open GI.RAM GI.Tables

variable {d : ℕ} {r : Rates} (w : Payload) (h : GammaHat d w.baseGroup)
  (hf : w.FaithfulFirst)

theorem ordered (g : Answers d) (qs : List (w.FirstTask h hf r)) :
    qs.flatMap (fun q => (w.firstResolve h hf r q).requests g) =
      qs.map (child w h hf) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons,List.map_cons,ih]
    rfl

theorem request_log (U : Reduction r d) (g : Answers d) :
    (w.firstPlan h hf U).requests g =
      ((U.expand (w.firstBase h hf) (w.firstTable h hf)).requests
        (w.inducedFirst h hf g r)).map (child w h hf) := by
  rw [Payload.firstPlan,Query.requests_substitute]
  exact ordered w h hf g _

namespace RawKernel

variable {deg k : ℕ} {T : ∀ d, 5 ≤ d → Reduction r d}
  (K : RawKernel deg k T) (C : First.Compress.Routine)

def kernel : Kernel deg k T where
  code := K.code.substitute (adapter C k)
  A := K.A + (1 + coefficient C k)
  b := max K.b (max C.E 1)
  run := by
    intro d hd w h hf g hg
    let f := w.inducedFirst h hf g r
    let D := (T d hd).expand (w.firstBase h hf) (w.firstTable h hf)
    obtain ⟨ys,hy,run⟩ := K.run d hd w h hf f (fun q => induced_valid w h hf q g hg)
    refine ⟨ys,?_,?_⟩
    · rw [Payload.firstPlan,Query.run_substitute]
      exact hy
    intro s hs hw
    obtain ⟨n,hn,hb⟩ := run s hs hw
    obtain ⟨m,hm,ht⟩ := hn.substitute (replaces w h hf C k g)
    refine ⟨m,?_,ht.trans ?_⟩
    · rw [request_log]
      exact hm
    rw [Payload.firstPlan,Query.localCost_substitute]
    exact composite_cost (by omega) (volume_charged w h hf g (D.requests f)) hb
      (compression_cost w h hf C k (D.requests f))

theorem linked (P : Program) :
    (K.kernel C).code.link P = K.code.link (.seq (prepare C k) P) :=
  Block.link_substitute _ _ _

theorem price_eq :
    (K.kernel C).A = K.A + (1 + coefficient C k) ∧
      (K.kernel C).b = max K.b (max C.E 1) := ⟨rfl,rfl⟩

end RawKernel

end GI.Graph.FirstPlans.Frame.Resolve
