module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Interface

@[expose] public section

/-!
# The outer channel of a visible table

Relabelling is invisible at the label `d+s`. The internal
program uses the same numbered generators as the outer table. We
associate the script of each translated question with its source
request before invoking the internal program.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

structure Channel where
  d : ℕ
  s : ℕ
  n : ℕ
  main : GI.CFSG.Factors
  hd : 5 ≤ d
  G : Type
  L : Type
  [group : Group G]
  [image : Group L]
  R : Numbered (d+s) s G
  t : Tables.Input G
  μ : G →* L
  hg : GammaHat d L
  hv : Visible μ t
  size : t.measure R ≤ n
  f : ∀ w : Terminal.Call d (Row.Enumeration.publicRates 0) n G (d+s), w.val.Reply
  script : Terminal.Call d (Row.Enumeration.publicRates 0) n G (d+s) → Script

attribute [instance] Channel.group Channel.image

namespace Channel

variable (x : Channel)

abbrev Request := (rates x.d).Request x.R x.t
abbrev Ask := Terminal.Call x.d (Row.Enumeration.publicRates 0) x.n x.G (x.d+x.s)
abbrev Wire (B : Type) := Terminal.Dialogue x.d (Row.Enumeration.publicRates 0) x.n x.G (x.d+x.s) B

abbrev task := Row.Enumeration.provider x.main 0 x.hd x.R x.μ x.t x.hd
  (Nat.le_add_right x.d x.s) x.hg x.hv x.size

abbrev path := x.task.body.requests x.f
abbrev reached (w : x.Ask) := w ∈ x.path
abbrev log := x.path.flatMap x.script
abbrev answer := GI.RAM.ShortRead.Pullback.reply x.R.action (x.task.body.run x.f)
abbrev question (w : x.Ask) := (Ordinary.Table.request x.R w.val).encode
abbrev response (w : x.Ask) := w.val.problem.response (addAuxiliary x.R w.val.extra) (x.f w)

abbrev sound := ∀ w : x.Ask, x.reached w → Projected x.s x.μ w.val (x.f w)

abbrev expand (q : x.Request) : x.Wire q.val.Reply := Translate.Enumeration.convert q
abbrev sent (w : x.Ask) := Relabel.call (Nat.le_add_right x.d x.s) w

abbrev service : ∀ w : x.Ask, w.val.Reply := fun w => x.f (x.sent w)

abbrev inner : Instance where
  d := x.d
  s := x.s
  main := x.main
  hd := x.hd
  G := x.G
  L := x.L
  R := x.R
  t := x.t
  μ := x.μ
  hg := x.hg
  hv := x.hv
  f := Query.induced x.expand x.service
  script q := ((x.expand q).requests x.service).flatMap fun w => x.script (x.sent w)

abbrev translated : x.Wire (Answer x.G) := Translate.Enumeration.apply x.inner.plan

theorem body : x.task.body = Relabel.apply (Nat.le_add_right x.d x.s) x.translated := rfl

end Channel

end GI.Quartic.TableRAM.Lifted
