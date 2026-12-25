module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Uniform
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Screen

@[expose] public section

/-!
# The three outcomes of a simple affine screen

The two continuations retain the subframe embedding into the same
ambient presentation. Query equations below identify the entire body
after its deterministic local charge.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Endgame

open GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Model.Reduced.Installed
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {T : Schedule}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

open GI.Quartic.OrdinaryRAM.Regular

namespace Screen

variable {A : Settings T} {y : α → Case A}

namespace Case

variable (y : Case A)

abbrev cap := GI.Faithful.Ordinary.Elementary.scanCap y.x.d y.x.size

abbrev decision := y.b.x.screen y.cap y.simple

abbrev outcome := y.decision.out

abbrev Wide := y.b.x.WideOrbit y.cap

theorem cap_pos : 0 < y.cap :=
  Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ((by decide : 0 < 16).trans_le y.b.bounds.large)

def vectors (w : y.Wide) (v : y.b.M.V) (hv : y.b.x.origin = some v) :
    y.b.M.VectorPair :=
  let ne := w.moving y.cap_pos v hv
  ⟨v,y.b.x.target + v,ne.1,ne.2⟩

abbrev linear (p : y.b.M.VectorPair) :=
  (A y.x).principal y.b.i y.b.bounds y.b.positive y.simple p

abbrev rows (w : y.b.x.Seed) (hn : ¬ GI.Vector.Affine.Principal y.b.M.action y.b.x.f) :=
  w.selectedTable y.simple hn

abbrev perfect (w : y.b.x.Seed) (hn : ¬ GI.Vector.Affine.Principal y.b.M.action y.b.x.f) :=
  let s := y.rows w hn
  (A y.x).uniform y.b.i y.b.bounds s
    (w.selected_visible y.simple hn (y.x.y.problem.denote.comp y.b.i.into) y.b.i.fixed)
    ((w.selected_measure y.simple hn y.b.bounds).trans ((AffineSolve.fullFits y.b.bounds.large).trans
      (Principal.Enumeration.size_le y.x.d y.b.bounds.large)))

def route : y.b.x.Reply ⊕ (y.b.x.Shape × PLift y.Wide) → y.root.Dialog y.b.M.Raw
  | .inl z => .done z.answer
  | .inr (.linear v hv,h) => (y.linear (y.vectors h.down v hv)).body
  | .inr (.perfect w hn,_) => .charge (Nonprincipal.Enumeration.tableCharge w y.simple hn y.x.size) (y.perfect w hn).body

end Case

namespace Shape

open GI.Vector.Affine.Job.Seed

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N M : GI.Vector.Affine.Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    {r : Rates} {wp cp wt ct : Monomial} (hd : 5 ≤ d)
    (T : TablesAt N μ n r (fullTableSize.eval (Scales.mk d).P n)
      (wt.eval (GI.Enumeration.workScale d) n) (ct.eval (Scales.mk d).P n))
    (i : Subframe N μ M) (hz : M.Bounds n) (hs : M.action.Simple)
    (F : ∀ v : M.VectorPair, Stage d n r (Relative.presentation N) μ v.Good
      (wp.eval (GI.Enumeration.workScale d) n) (cp.eval (Scales.mk d).P n))
    (x : GI.Vector.Affine.Job M)

def body : x.Reply ⊕ (x.Shape × PLift (x.WideOrbit (GI.Faithful.Ordinary.Elementary.scanCap d n))) →
    Terminal.Dialogue d r n N.G (d + Fintype.card P) M.Raw
  | .inl z => .done z.answer
  | .inr (.linear v hv,h) =>
      let pos := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ((by decide : 0 < 16).trans_le hz.large)
      let ne := h.down.moving pos v hv
      (F ⟨v,x.target + v,ne.1,ne.2⟩).body
  | .inr (.perfect w hn,_) =>
      .charge (Nonprincipal.Enumeration.tableCharge w hs hn n)
        (T i hz (w.selectedTable hs hn) (w.selected_visible hs hn (μ.comp i.into) i.fixed)
          (w.selected_measure hs hn hz)).body

private theorem inspect {X Y Z R : Type} (o : X ⊕ Y) (put : Z → R) (read : X ⊕ Y → R)
    (l : ∀ x, o = .inl x → Z) (r : ∀ y, o = .inr y → Z)
    (left : ∀ x h, put (l x h) = read (.inl x))
    (right : ∀ y h, put (r y h) = read (.inr y)) :
    put (Sum.rec (motive := fun t => o = t → Z) l r o rfl) = read o := by
  cases o with
  | inl x => exact left x rfl
  | inr y => exact right y rfl

theorem eq (main : GI.CFSG.Factors) :
    (Nonprincipal.Enumeration.simpleDirect hd main T i hz hs F x).body =
      .charge (Nonprincipal.Enumeration.screenCharge n (x.screen (GI.Faithful.Ordinary.Elementary.scanCap d n) hs))
        (body T i hz hs F x (x.screen (GI.Faithful.Ordinary.Elementary.scanCap d n) hs).out) := by
  unfold Nonprincipal.Enumeration.simpleDirect
  dsimp only [Stage.widen,Stage.charge]
  apply congrArg (Query.charge _)
  apply inspect (x.screen (GI.Faithful.Ordinary.Elementary.scanCap d n) hs).out
    (fun z : Terminal.Stage d n r (Relative.presentation N) μ x.Good
      ((Nonprincipal.Enumeration.directTail wp wt).eval (GI.Enumeration.workScale d) n)
      ((Nonprincipal.simpleCalls cp ct).eval (Scales.mk d).P n) => z.body)
    (body T i hz hs F x)
  · intro z _
    rfl
  · rintro ⟨s,_⟩ _
    cases s <;> rfl

end Shape

namespace Case

variable (y : Case A)

theorem stage_eq :
    y.stage.body = .charge (Nonprincipal.Enumeration.screenCharge y.x.size y.decision) (y.route y.outcome) := by
  refine (Shape.eq y.x.hd
    (TablesAt.restrict (A y.x).uniform ((AffineSolve.fullFits y.b.bounds.large).trans
      (Principal.Enumeration.size_le y.x.d y.b.bounds.large)))
    y.b.i y.b.bounds y.simple
    ((A y.x).principal y.b.i y.b.bounds y.b.positive y.simple) y.b.x (Setup.site (x := y.x)).S.models).trans ?_
  apply congrArg (Query.charge _)
  change Shape.body (TablesAt.restrict (A y.x).uniform ((AffineSolve.fullFits y.b.bounds.large).trans
      (Principal.Enumeration.size_le y.x.d y.b.bounds.large)))
    y.b.i y.b.bounds y.simple ((A y.x).principal y.b.i y.b.bounds y.b.positive y.simple)
    y.b.x y.outcome = y.route y.outcome
  cases y.outcome with
  | inl z => rfl
  | inr z =>
    obtain ⟨s,r⟩ := z
    cases s <;> rfl

end Case

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM
