module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Compiled
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Arms

@[expose] public section

/-!
# Physical upper intersections with a carried top action

The gate computes the outgoing bit from the endpoint of the interval
walk. Successful exits use the short question at the root's measure.
All other exits transmit the original visible child frame, preserving
its complete ordered top action and the parent's saved word.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

open GI.Quartic.Large.Replay (record)

namespace Exit.Target

variable {a : Site} (x : Target a) {m N : ℕ} (r : Engine)

abbrev visibleChannel (a : Site) (m : ℕ) := a.visible.channel a.P a.f a.node m a.d

theorem visible_run (hN : 1 ≤ N) (prep : Checked m N r a.j.measure a.hd x.G)
    (good : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z)) (limit : ℕ) :
    let v := visibleUpper a.j.measure x.G
    Run a.visible a.P a.f a.node m a.d (r.routine m).code v.input
      (v.reply (x.branch.body.run a.f)) (x.branch.visits a.f)
      (x.branch.body.requests a.f) limit ((r.routine m).fee N) := by
  intro v
  have hb := r.price m hN
  have hl : v.input.length ≤ r.bound N := prep.length
  unfold branch Raised.route
  split
  · rename_i hn
    let q := x.request hn
    change Run _ _ _ _ _ _ _ _ (x.result hn) [] [q] _ _
    refine ⟨[Sum.inr q],rfl,rfl,fun w _ => ?_⟩
    have h := prep.test (record v.input w)
    rw [marked,ite_eq_left hn] at h
    have h₁ : (visibleChannel a m).request (.inr q) = slot (false :: x.ask) := rfl
    have h₂ : (visibleChannel a m).reply (.inr q) = slot (x.read hn) := rfl
    have finish := prep.finish a.t.rates.operation (a.f q) (good q) w
    refine ⟨_,terminal (C := visibleChannel a m) rfl rfl (.inr q) w h₁ h₂ h finish,?_⟩
    have hr : (x.read hn).length ≤ r.bound N := prep.size (a.f q) (good q)
    omega
  · rename_i hn
    let z := x.child hn
    let y := a.go z
    change Run _ _ _ _ _ _ _ _ (x.v.encodeReply ((y.bind fun b => .done b).run a.f))
      [z] ((y.bind fun b => .done b).requests a.f) _ _
    erw [Query.run_bind,Query.run,Query.requests_bind,Query.requests,List.append_nil]
    refine ⟨[Sum.inl z],rfl,List.append_nil _,fun w _ => ?_⟩
    have h := prep.test (record v.input w)
    rw [marked,ite_eq_right hn] at h
    have h₁ : (visibleChannel a m).request (.inl z) = slot (true :: false :: v.input) := rfl
    have h₂ : (visibleChannel a m).reply (.inl z) = slot (x.v.encodeReply (y.run a.f)) := rfl
    exact ⟨_,recursive (C := visibleChannel a m) rfl rfl (.inl z) w h₁ h₂ h,by omega⟩

end Exit.Target

namespace Site

variable (a : Site)

theorem visible_upper (W : Large.Linear.Engine.Traversal) (m p : ℕ)
    (c : Controller) (N : ℕ) (hN : 1 ≤ N) (h : 2 ≤ N^p)
    (hd : a.d ≤ N^p) (hf : (Scales.mk a.d).W ≤ N^p) (hm : a.j.measure ≤ N^p)
    (hv : ∀ x : Exit.Target a, x.v.measure ≤ N^p)
    (good : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z))
    (hc : c.arm .upper = (Exit.engine W m p).routine m) : a.VisibleUpper m c N := by
  constructor
  intro x
  unfold VisiblePerforms
  rw [hc]
  exact x.visible_run _ hN (Exit.checked W m p a.j.measure a.hd x.G h hd hf hm (hv x)) good _

end Site
end GI.Quartic.OrdinaryRAM.Regular

