module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Target

@[expose] public section

/-!
# One physical call for each ordinary exit

The terminal arm asks exactly the short question permitted by the
parent's grant and then runs the decoder. The recursive arm calls the
particular child selected by the raised port. The raw reply already
has the required numbering, so that arm has no decoder.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Exit.Target

open GI.Quartic.Large.Replay (record)

variable {a : Site} (x : Target a) {m N : ℕ} (r : Engine)

abbrev channel (a : Site) (m : ℕ) := a.wire.channel a.P a.f a.node m a.d

theorem run (hN : 1 ≤ N) (prep : x.Prepared r m N) (limit : ℕ) :
    Run a.wire a.P a.f a.node m a.d (r.routine m).code x.word.input
      (x.word.reply (x.branch.body.run a.f)) (x.branch.visits a.f)
      (x.branch.body.requests a.f) limit ((r.routine m).fee N) := by
  have hb := r.price m hN
  have hl := prep.length
  unfold branch Raised.route
  split
  · rename_i hn
    let q := x.request hn
    change Run _ _ _ _ _ _ _ _ (x.result hn) [] [q] _ _
    refine ⟨[Sum.inr q],rfl,rfl,fun w _ => ?_⟩
    have h := prep.test (record x.word.input w)
    rw [mark,ite_eq_left hn] at h
    have h₁ : (channel a m).request (.inr q) = slot (false :: x.ask) := rfl
    have h₂ : (channel a m).reply (.inr q) = slot (x.read hn) := rfl
    refine ⟨_,terminal (C := channel a m) rfl rfl (.inr q) w h₁ h₂ h (prep.finish hn w),?_⟩
    have hr := prep.size hn
    omega
  · rename_i hn
    let z := x.child hn
    let y := a.go z
    change Run _ _ _ _ _ _ _ _ (x.v.encodeReply ((y.bind fun b => .done b).run a.f))
      [z] ((y.bind fun b => .done b).requests a.f) _ _
    erw [Query.run_bind,Query.run,Query.requests_bind,Query.requests,List.append_nil]
    refine ⟨[Sum.inl z],rfl,List.append_nil _,fun w _ => ?_⟩
    have h := prep.test (record x.word.input w)
    rw [mark,ite_eq_right hn] at h
    have h₁ : (channel a m).request (.inl z) = slot (true :: false :: x.word.input) := rfl
    have h₂ : (channel a m).reply (.inl z) = slot (x.v.encodeReply (y.run a.f)) := rfl
    exact ⟨_,recursive (C := channel a m) rfl rfl (.inl z) w h₁ h₂ h,by omega⟩

theorem performs (hN : 1 ≤ N) (prep : x.Prepared r m N) (c : Controller)
    (h : c.arm .upper = r.routine m) :
    a.Performs m c N .upper x.word x.branch := by
  unfold Site.Performs
  rw [h]
  exact x.run r hN prep _

end Exit.Target

end GI.Quartic.OrdinaryRAM.Regular

