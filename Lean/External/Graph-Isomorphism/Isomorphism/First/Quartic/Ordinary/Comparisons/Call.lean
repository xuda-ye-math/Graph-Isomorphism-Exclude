module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets
public import Isomorphism.First.Quartic.Ordinary.Regular.Arms

@[expose] public section

/-!
# Restoration exits over a direct or a copied frame

The enclosing scope for a copied presentation is larger than the
scope of the ordinary ticket. A call keeps this scope for the short
question but always uses an edge of the original mixed node.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.Large.Replay (record)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch)
open Exit

structure Call (a : Site) where
  u : Internal a.d
  F : Frame u
  p : GI.Bound.Monomial
  scope : a.R.Raised F p a.t.depth
  grant : Raised.Grant a.t.a p a.t.depth a.t.rates a.t.rules a.j
  v : Internal a.d
  G : Frame v
  exact : G.Exact
  compact : v.Compact
  top : G.topLog ≤ F.topLog
  size : v.measure ≤ (Stage.ticketMeasure a.t.a).eval (Scales.mk a.d).P u.measure
  edge : ¬ G.Reached a.hd → a.y.frame.OrdinaryEdge G a.t.a

namespace Call

variable {a : Site} (x : Call a)

def branch :=
  Raised.route a.go x.scope x.grant x.G a.hd x.top x.size
    (fun hn => a.y.childPort a.h.paths a.L.X x.G (x.edge hn))

def child (hn : ¬ x.G.Reached a.hd) :=
  (a.y.childPort a.h.paths a.L.X x.G (x.edge hn)).child

def request (hn : x.G.Reached a.hd) : a.R.Request a.t.rules :=
  ⟨(x.G.question a.hd).pureTop,x.scope.allowed
    x.grant x.G a.hd x.top x.size hn⟩

def word := visibleUpper a.j.measure x.G

def ask := ShortRead.Second.question a.j.measure (x.G.question a.hd).pureTop

def mark := if x.G.Reached a.hd then true :: x.ask else false :: x.word.input

def read (hn : x.G.Reached a.hd) := (x.request hn).val.wireReply (a.f (x.request hn))

def result (hn : x.G.Reached a.hd) :=
  x.v.encodeReply (x.G.process a.hd a.t.rates.operation (a.f (x.request hn))).1

structure Prepared (r : Exit.Engine) (m N : ℕ) : Prop where
  length : x.word.input.length ≤ r.bound N
  test : ∀ w, Batch r.probe (held (k := m) (d := a.d) x.word.input w)
    (held x.mark w) (r.bound N)
  size : ∀ hn, (x.read hn).length ≤ r.bound N
  finish : ∀ hn w, Batch r.process (held (k := m) (d := a.d) (record (x.read hn) x.word.input) w)
    (held (x.result hn) w) (r.bound N)

variable {m N : ℕ} (r : Exit.Engine)

abbrev channel (a : Site) (m : ℕ) := a.visible.channel a.P a.f a.node m a.d

theorem run (hN : 1 ≤ N) (prep : x.Prepared r m N) (limit : ℕ) :
    Run a.visible a.P a.f a.node m a.d (r.routine m).code x.word.input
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

end Call

end GI.Quartic.OrdinaryRAM.Regular.Comparison
