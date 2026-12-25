module

public import Isomorphism.SingleExponential.Tables.Volumes
public import Isomorphism.SingleExponential.Tables.Ports
public import Isomorphism.First.Caller.Resolve.Actual
public import Isomorphism.First.Caller.Complete

@[expose] public section

/-!
# The installed first table at single-exponential cost

One closed block realizes the dialogue on every degree and every
valid graph payload. Faithful request compression, restoration of the
paired generators and production of the final graph record use the
existing verified caller. The chosen block is uniform in all inputs.
-/

noncomputable section

namespace GI.SingleExponential.Table

open GI.RAM GI.Graph.FirstPlans GI.Graph.FirstPlans.Frame
open GI.Quartic.OrdinaryRAM.Regular

variable {k : ℕ} (hk : 42 ≤ k) (main : GI.CFSG.Factors)

include hk in
theorem raw_exists : Nonempty (Resolve.RawKernel 40 k (reduction main)) := by
  obtain ⟨r,run⟩ := Layers.Source.NextAt.compile (Execution.next main) 36
  refine ⟨⟨r.code,r.A * 5 ^ r.b,7*r.b,?_⟩⟩
  intro d hd w h hf f good
  let x : Execution := ⟨d,hd,w,h,hf,f,good⟩
  refine ⟨(w.ambient (x.result main)).map Prod.fst,List.Perm.refl _,?_⟩
  intro s hs input
  obtain ⟨n,exec,hn⟩ := run (x.source main) ⟨x,rfl⟩ (x.path main) x.question x.reply rfl
  obtain ⟨m,bound,hm⟩ := x.synchronous s hk hs input exec
  exact ⟨m,bound,hm.trans (hn.trans (x.charge main r))⟩

def rawKernel (hk : 42 ≤ k) (main : GI.CFSG.Factors) : Resolve.RawKernel 40 k (reduction main) :=
  Classical.choice (raw_exists hk main)

def caller (hk : 42 ≤ k) (main : GI.CFSG.Factors) :
    Caller (Frame.outer 40) (Alternative.Direct.inner k) (reduction main) :=
  (rawKernel hk main).actual.complete (reduction_correct main)

end GI.SingleExponential.Table
