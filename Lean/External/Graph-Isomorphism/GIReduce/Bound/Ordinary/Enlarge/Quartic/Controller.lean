module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Branches
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Top
public import GIReduce.Abelian.Types.Ordinary.Quartic.Jobs

@[expose] public section

/-!
# Mixed recursion with a quartic work scale

An ordinary step includes its setup and all questions asked by the
local router. Only the work of answering a question is evaluated at
the larger scale. Every dispatched job and every ordinary return uses
the same mixed path and the original measure of the root.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Simple GI.Tasks

variable {d k e : ℕ} {hd : 5 ≤ d} {j u : Internal d} {R : Frame j}
    {t : Raised.Plan} {table q : Rules}

theorem single_work (t : Raised.Plan) (j u : Internal d) (hd : 5 ≤ d)
    (hm : u.measure ≤ t.domain.asWork.eval (Scales.mk d).F j.measure) :
    Raised.oneWork j u t.a t.rates t.domain (localWork t.other j) ≤
      t.singleWork.eval (GI.Quartic.workScale d) j.measure := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := GI.Quartic.work_pos d
  have hs := Stage.local_work t.a t.rates u
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  apply Nat.add_le_add_left
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  rw [Monomial.substitute_eval]
  apply le_trans _ (Nat.add_le_add
    ((Stage.rowsWork t.a t.rates).monotone (GI.Quartic.old_work_le hd)
      (hm.trans (GI.Quartic.old_eval_le hd _ _)))
    (GI.Quartic.old_eval_le hd (Raised.comparisonWork t.a t.domain t.rates) j.measure))
  omega

theorem total_work (t : Raised.Plan) (F : Frame u) (j : Internal d) (hd : 5 ≤ d)
    (hm : u.measure ≤ t.domain.eval (Scales.mk d).P j.measure) :
    Raised.setupCost u t.b (t.fee.eval (Scales.mk d).F u.measure) + (7+6*F.taskMass) *
      Raised.oneWork j u t.a t.rates t.domain (localWork t.other j) ≤ work t j := by
  have hw := hm.trans (t.domain.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  have hq := hw.trans (GI.Quartic.old_eval_le hd _ _)
  apply le_trans _ (Monomial.plus_eval _ _ (GI.Quartic.work_pos d)
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Monomial.substitute_eval, Monomial.product_eval]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (Raised.Plan.number F hq) (single_work t j u hd hw))
  apply le_trans _ ((Router.work t.b t.a t.rates t.fee).monotone (GI.Quartic.old_work_le hd) hq)
  exact (Nat.le_add_right _ _).trans (Router.total F t.b t.a t.rates t.fee)

variable (S : Core t hd k) (h : Bounds t e table q) (T : ConfinedEquations hd k q)

/-- Auxiliary addresses include both kinds of active equation. They
can also contain the arbitrary relative groups produced by a split. -/
structure Addresses (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) where
  X : Tariff.Auxiliary.{1}
  linear : (Elementary.LinearSolver.jobs R t e hd k).Inclusion X
  orbit : (OrbitSolver.jobs R t e hd k).Inclusion X
  run : ∀ z (go : Mixed.Respond R t e X (.inr z)), Branch.Action go (work t j) (calls t j)

/-- In both ordinary presentations the scope of the raised top is
derived from the actual path to this ticket. -/
def regular (C : Addresses R t e hd k) (y : Mixed.Ticket R e)
    (go : Mixed.Respond R t e C.X (.inl y))
    (P : Supplier go S table y.frame) : Branch.Action go (work t j) (calls t j) :=
  let scope := S.scope h.paths y
  let H := S.ports h.paths y C.X
  let D := remaining S h.toCoverage y go C.linear C.orbit P
  let A := raisedTop h T y.exact (scope.after y.frame.selfScope)
  let V := fun z => raisedTop h T (y.frame.original_top y.exact z)
    (scope.after (y.frame.copyScope z))
  let L := (S.kit j).pick scope H D A V
  let fee := t.fee.eval (Scales.mk d).F y.job.measure
  (Raised.action S.affine S.bounded fee L rfl rfl rfl (fun _ h => h)).widen go
    (total_work t y.frame j hd scope.measure) (t.calls y.frame j scope.measure)

/-- Algorithms required at a single node, with recursive results
available only through its permitted outgoing edges. -/
structure Handlers (R : Frame j) (S : Core t hd k) (e : ℕ) (table : Rules)
    extends Addresses R t e hd k where
  compare : ∀ (y : Mixed.Ticket R e) (go : Mixed.Respond R t e X (.inl y)),
    Supplier go S table y.frame

variable (L : Handlers R S e table)

def actions : ∀ x (go : Mixed.Respond R t e L.X x),
    Branch.Action go (work t j) (calls t j)
  | .inl y, go => regular S h T L.toAddresses y go (L.compare y go)
  | .inr z, go => L.run z go

def program : (Mixed.family R e L.X).Program (fun z : R.Request t.rules => z.val.Reply) where
  expand x go := (actions S h T L x go).body
  visits x go := (actions S h T L x go).visits

theorem program_correct : (program S h T L).Correct (fun z y => z.val.Good y) :=
  fun x go => (actions S h T L x go).valid

theorem program_balanced : (program S h T L).Balanced :=
  fun x go => (actions S h T L x go).balanced

theorem program_priced : (program S h T L).Priced (work t j) (calls t j) :=
  ⟨fun x go => (actions S h T L x go).localCost,
    fun x go => (actions S h T L x go).requests⟩

def execution (he : R.Exact) (hm : 0 < R.taskMass) : R.Execution t.rules where
  B := Mixed.family R e L.X
  root := .inl (Mixed.Ticket.initial R he hm)
  label := rfl
  mass := rfl
  result := rfl
  good _ h := h
  program := program S h T L

end GI.Faithful.Ordinary.Frame.Quartic
