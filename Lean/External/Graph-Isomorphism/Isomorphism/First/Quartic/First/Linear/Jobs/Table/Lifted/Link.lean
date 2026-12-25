module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Run
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.Question
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Rebase.Reply
public import GIReduce.Vector.Homogeneous.Enumeration.Lift.Transport

@[expose] public section

/-!
# Embedding a table channel in the ambient cover

The embedding preserves the permutation action at every point. We
still change the generator prefix of each physical request, since it
must list the generators of the larger presentation.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Tables.Fixed GI.Tables.Fixed.Quartic

open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

structure Link where
  d : ℕ
  s : ℕ
  m : ℕ
  n : ℕ
  r : Rates
  main : GI.CFSG.Factors
  hd : 5 ≤ d
  G : Type
  H : Type
  L : Type
  [source : Group G]
  [target : Group H]
  [image : Group L]
  R : Numbered (d+s) s G
  T : Numbered (d+s) s H
  i : G →* H
  μ : H →* L
  injective : Function.Injective i
  same : ∀ g, T.action (i g) = R.action g
  full : μ.ker ≤ i.range
  t : Tables.Input G
  hg : GammaHat d L
  hv : Visible (μ.comp i) t
  size : t.measure R ≤ m
  f : ∀ w : Terminal.Call d r n H (d+s), w.val.Reply
  script : Terminal.Call d r n H (d+s) → Script

attribute [instance] Link.source Link.target Link.image

namespace Link

variable (x : Link)

abbrev Ask := Terminal.Call x.d x.r x.n x.H (x.d+x.s)

abbrev SmallAsk := Terminal.Call x.d (Row.Enumeration.publicRates 0) x.m x.G (x.d+x.s)

abbrev resolve (w : x.SmallAsk) := Lift.Enumeration.resolve x.R x.T x.i x.r x.n w

abbrev inner : Channel where
  d := x.d
  s := x.s
  n := x.m
  main := x.main
  hd := x.hd
  G := x.G
  L := x.L
  R := x.R
  t := x.t
  μ := x.μ.comp x.i
  hg := x.hg
  hv := x.hv
  size := x.size
  f := Query.induced x.resolve x.f
  script w := ((x.resolve w).requests x.f).flatMap x.script

abbrev task := Lift.Enumeration.transport x.R x.T x.i x.inner.task.body x.r x.n
abbrev path := x.task.requests x.f
abbrev reached (w : x.Ask) := w ∈ x.path
abbrev sound := ∀ w : x.Ask, x.reached w → Projected x.s x.μ w.val (x.f w)
abbrev log := x.path.flatMap x.script
abbrev answer := GI.RAM.ShortRead.Pullback.reply x.R.action (x.task.run x.f)
abbrev question (w : x.Ask) := (Ordinary.Table.request x.T w.val).encode
abbrev response (w : x.Ask) := w.val.problem.response (addAuxiliary x.T w.val.extra) (x.f w)

theorem path_eq : x.path =
    x.inner.path.flatMap fun w => (x.resolve w).requests x.f :=
  Query.requests_substitute _ _ _

theorem log_eq : x.log = x.inner.log := by
  rw [log,x.path_eq,List.flatMap_assoc]

theorem answer_eq : x.answer = x.inner.answer := by
  rw [answer,task,Lift.Enumeration.transport,Query.run_substitute]

theorem valid (h : x.sound) : x.inner.sound := by
  intro w hw
  apply Lift.Enumeration.valid x.R x.T x.i w x.f x.μ x.injective x.full
    (x.inner.task.plain x.inner.f w hw)
  intro u hu
  exact h _ (by rw [reached,x.path_eq]; exact List.mem_flatMap.mpr ⟨w,hw,hu⟩)

end Link

end GI.Quartic.TableRAM.Lifted
