module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Protocol
public import GIReduce.Bound.Ordinary.Table.Local.Substitute

@[expose] public section

/-!
# The short port of a table calculation

Both adapters use the same packet-size guard. Its truth on the actual
trace follows from the price of the reduction, including for arbitrary
replies. The message prefix accounts for the calling convention at the
parent. The table code never needs to resolve the proof of admissibility.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

inductive Mode {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)
  | direct
  | split (S : Ordinary.Table.Local.Split R)

namespace Mode

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G}
    {j : Internal d} {F : Ordinary.Frame j} {c : Ordinary.Rules}
    {r : Rates} {t : Tables.Input G}

def Supports (F : Ordinary.Frame j) (c : Ordinary.Rules) (r : Rates) (t : Tables.Input G) :
    Mode R → Prop
  | .direct => Ordinary.Table.Limits F c r R t
  | .split S => Ordinary.Table.Local.Limits F c r S t

def adapt : (m : Mode R) → m.Supports F c r t →
    ∀ w : r.Request R t, Query (fun z : F.Request c => z.val.Reply) w.val.Reply
  | .direct, h => Ordinary.Table.convert h
  | .split _, h => Ordinary.Table.Local.convert h

theorem correct (m : Mode R) (h : m.Supports F c r t)
    (f : ∀ z : F.Request c, z.val.Reply) (w : r.Request R t)
    (hw : w.val.measure R ≤ r.localPrice.bits.eval (Scales.mk d).P (t.measure R))
    (hf : ∀ z ∈ (m.adapt h w).requests f, z.val.Good (f z)) :
    w.val.Good s ((m.adapt h w).run f) := by
  cases m with
  | direct => exact Ordinary.Table.convert_correct h w f hw hf
  | split S => exact Ordinary.Table.Local.convert_correct h w f hw hf

end Mode

structure Call where
  d : ℕ
  s : ℕ
  G : Type
  [group : Group G]
  R : Numbered d s G
  t : Tables.Input G
  r : Rates
  T : Reduction r d
  j : Internal d
  F : Ordinary.Frame j
  c : Ordinary.Rules
  mode : Mode R
  support : mode.Supports F c r t
  f : ∀ z : F.Request c, z.val.Reply
  header : Bits

attribute [instance] Call.group

namespace Call

variable (x : Call)

abbrev Task := x.r.Request x.R x.t
abbrev ShortTask := x.F.Request x.c
abbrev dispatch := x.mode.adapt x.support
abbrev inner := x.T.expand x.R x.t
abbrev outer := x.inner.substitute x.dispatch
abbrev message (z : x.ShortTask) := (x.header ++ z.val.encode, z.val.wireReply (x.f z))
abbrev log := (x.outer.requests x.f).map x.message
abbrev answer := Pullback.reply x.R.action (x.outer.run x.f)
abbrev valid := ∀ z ∈ x.outer.requests x.f, z.val.Good (x.f z)

def session : Session where
  d := x.d
  s := x.s
  G := x.G
  R := x.R
  t := x.t
  r := x.r
  f := Query.induced x.dispatch x.f
  script w := ((x.dispatch w).requests x.f).map x.message

theorem log_eq : x.session.visible x.inner = x.log := by
  change (x.inner.requests (Query.induced x.dispatch x.f)).flatMap
    (fun w => ((x.dispatch w).requests x.f).map x.message) =
    ((x.inner.substitute x.dispatch).requests x.f).map x.message
  rw [Query.requests_substitute,List.map_flatMap]

theorem answer_eq : x.session.result x.inner = x.answer := by
  unfold answer outer
  rw [Query.run_substitute]
  rfl

theorem size (hp : x.T.Priced) (w : x.Task) (hw : x.session.used x.inner w) :
    w.val.measure x.R ≤ x.r.localPrice.bits.eval (Scales.mk x.d).P (x.t.measure x.R) :=
  (hp x.R x.t x.session.f).2.2 w hw

theorem sent (hf : x.valid) (w : x.Task) (hw : x.session.used x.inner w) :
    ∀ z ∈ (x.dispatch w).requests x.f, z.val.Good (x.f z) := by
  intro z hz
  apply hf
  rw [outer,Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨w,hw,hz⟩

theorem good (hp : x.T.Priced) (hf : x.valid) : x.session.valid x.inner :=
  fun w hw => x.mode.correct x.support x.f w (x.size hp w hw) (x.sent hf w hw)

end Call

theorem adapted {α : Type} {Γ : Context α} {x : α → Call}
    (run : Executes Γ (fun i => (x i).session) (fun i => (x i).inner)) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) :=
  Plays.congr run (fun i => (x i).log_eq) (fun i => (x i).answer_eq)

end GI.Quartic.TableRAM
