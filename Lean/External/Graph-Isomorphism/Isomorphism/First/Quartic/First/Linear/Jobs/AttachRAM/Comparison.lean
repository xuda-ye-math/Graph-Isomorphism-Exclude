module

public import GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.AllCases
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Blank

@[expose] public section

/-!
# The three cases of a call to a simultaneous chart

The blank branch and the cheap branch each make one ordinary
dispatch. In the selected case, the matching fragment can be
followed by the ordinary and center tests. The same interpretation
of wire labels is used throughout.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

structure Comparison where
  x : Trial
  t : Raised.Plan
  e : ℕ
  j : Internal x.d
  R : Frame j
  k : ℕ
  S : Core t x.hd k
  rules : Rules
  budget : Bounds t e (lateTable t) rules
  large : 126 ≤ t.a
  w : ℕ
  hw : x.L.Bounded w x.s
  v : x.I → ℕ
  adm : ∀ i, Admissible (x.K i) (v i)
  pos : 1 ≤ total v
  X : Tariff.Auxiliary.{1}
  A : AuxWire X
  P : (Mixed.family R e X).Program (fun z : R.Request t.rules => z.val.Reply)
  f : R.ShortAnswers t.rules
  good : ∀ z : R.Request t.rules, z.val.Good (f z)
  node : Mixed.Ticket R e ⊕ X.Job
  reach : Mixed.Reached R e (state x.K v x.Q w x.n x.s)
  hl : (Mixed.family R e X).label node = (state x.K v x.Q w x.n x.s).label
  localMass : total v ≤ 2 * R.maxLog
  hm : (Mixed.family R e X).mass node = total v
  size : x.measure = j.measure
  gate : Prop
  full : gate → listGroup x.C.invisible ≤ listGroup x.z.right.generators
  normalized : gate → (Match.side x.q x.z.left).map x.π = (Match.side x.q x.z.right).map x.π ∧
    x.z.left.rep = 1 ∧ x.π (x.q x.z.right.rep) = 1

namespace Comparison

variable (y : Comparison)

abbrev go := y.P.recall y.node
abbrev price := y.budget.paths
abbrev Answer := Tables.Answer y.x.H
abbrev Body := GeneralCenters.Conditional y.go y.x.z y.gate y.x.n
  (GeneralCenters.reserve (work y.t y.j)) (GeneralCenters.reserve (calls y.t y.j))

abbrev program : y.Body :=
  y.x.valid.enumerationAllCases y.x.B y.x.gen y.x.gamma y.x.z y.x.L y.x.action y.x.degree y.x.linked
    y.hw y.x.moves y.x.onto y.x.uniform y.x.U y.S y.budget y.large y.adm y.pos y.go y.reach
    y.hl y.localMass y.full y.normalized y.hm

abbrev observes (p : y.Body) (l : Script) :=
  Callback.visible y.A y.P y.f y.node (p.visits y.f) (p.body.requests y.f) l

abbrev answer (p : y.Body) := p.body.run y.f

theorem kind : ((Mixed.family y.R y.e y.X).label y.node).kind = .preliminary := by
  rw [y.hl]
  rfl

abbrev emptyCase (h : y.x.blank) : y.Body :=
  GeneralPair.enumerationSingle (y.x.valid.enumerationTrivialPacked y.x.B y.x.gen y.x.gamma y.x.z y.x.action
    y.x.degree (y.x.valid.blank_iff.mp h) y.S.models y.S.estimates y.go y.price
    y.x.hd y.reach y.hl y.full) y.kind y.hm

abbrev rows (h : ¬ y.x.blank) := y.x.valid.present h y.x.uniform

abbrev smallCase (h : ¬ y.x.blank) (hs : y.x.C.selected ≠ true) : y.Body :=
  GeneralPair.enumerationSingle (y.x.valid.enumerationCheapPacked y.x.B y.x.gen y.x.gamma y.x.z y.x.L
    ⟨y.x.action,y.x.degree,y.x.linked,y.rows h⟩ y.hw (y.x.valid.inexpensive y.S.models y.adm hs)
    y.S.models y.S.estimates y.go y.price y.x.hd y.reach y.hl y.full) y.kind y.hm

abbrev general (h : ¬ y.x.blank) (hs : y.x.C.selected = true) : y.Body :=
  y.x.valid.enumerationSelectedAction y.x.B y.x.gen y.x.gamma y.x.z y.x.L y.x.action y.x.degree y.x.linked
    y.hw y.x.moves y.x.onto y.x.uniform y.x.U y.S y.budget y.large y.adm y.pos y.go y.reach
    y.hl y.localMass y.full y.normalized y.hm (y.rows h) hs

theorem empty_eq (h : y.x.blank) : y.program = y.emptyCase h := by
  unfold program Cover.Chart.Valid.enumerationAllCases
  exact dite_eq_left h

theorem small_eq (h : ¬ y.x.blank) (hs : y.x.C.selected ≠ true) : y.program = y.smallCase h hs := by
  unfold program Cover.Chart.Valid.enumerationAllCases
  rw [dite_eq_right h]
  exact dite_eq_right hs

theorem general_eq (h : ¬ y.x.blank) (hs : y.x.C.selected = true) : y.program = y.general h hs := by
  unfold program Cover.Chart.Valid.enumerationAllCases
  rw [dite_eq_right h]
  exact dite_eq_left hs

end Comparison

end GI.Quartic.Large.Linear.Jobs.AttachRAM
