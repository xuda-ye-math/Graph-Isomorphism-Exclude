module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Frame
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Reentry

@[expose] public section

/-!
# Decoding an ordinary callback at a chart

The gate and the trace condition are used only for correctness. The
program, terminal test, visit list and bounds are independent of both.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

noncomputable section

open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)

open GI.Bound GI.Tasks GI.Height GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe i

variable [Fintype I] [DecidableEq I] (L : C.Layout) (data : h.Geometry L)
    {k : ℕ} {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job} {y : Mixed.State}
    (go : Mixed.Respond R T k X node)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k y) (hl : (Mixed.family R k X).label node = y.label)
    {m : ℕ} (hm : (h.frame B hb hg z L data).taskMass ≤ m)
    (edge : Mixed.Edge d (Mixed.factor d k) y (Mixed.ordinary (h.frame B hb hg z L data)))
    {guard gate : Prop} (full : guard → gate → listGroup N ≤ listGroup z.right.generators)

def dispatch : Branch.Fragment go (Tables.Answer H) (fun a => gate → z.Correct a) guard m 0
    (T.totalWork.eval (Scales.mk d).F j.measure / 3)
    (T.totalCalls.eval (Scales.mk d).P j.measure / 3) := by
  let p := (Mixed.reentry go models est price hd reach hl (h.frame B hb hg z L data)
    (h.frame_exact B hb hg z L data) (h.job_compact B hb hg z) edge).adapt
      (guard' := guard) (fun _ => trivial) hm (le_refl 0)
  exact {
    body := p.body.bind (fun a => .done (recover N z a))
    visits := p.visits
    valid := by
      intro f h₀ hf hr h₁
      simp only [Query.run_bind,Query.run]
      unfold ValidShort at hf
      simp only [Query.requests_bind,Query.requests,List.append_nil] at hf
      exact h.job_good B hb hg z (full h₀ h₁) _ (p.valid f h₀ hf hr)
    localCost := by
      intro f h₀
      rw [Query.localCost_bind,Query.localCost,add_zero]
      exact p.localCost f h₀
    requests := by
      intro f h₀
      rw [Query.requests_bind,Query.requests,List.append_nil]
      exact p.requests f h₀
    fourth := p.fourth
  }

end

end GI.Abelian.Preliminary.Cover.Chart.Cut
