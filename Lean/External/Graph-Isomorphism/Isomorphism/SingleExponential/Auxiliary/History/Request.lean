module

public import Isomorphism.SingleExponential.Auxiliary.History.Both
public import Isomorphism.SingleExponential.Auxiliary.History.Endpoints

@[expose] public section

/-!
# Coupling two common projection tests

The span intersection and the later restriction by a forced subspace
both impose constraints on two prescribed translates. A failed
constraint produces a projected question on the original letters.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite

variable {w : Site} {t : w.Prepared}

abbrev Bad {w : Site} (t : w.Prepared) := t.route.Left ⊕ t.route.Right

abbrev ask {w : Site} (t : w.Prepared) (b : t.Bad) : w.Probe :=
  b.elim t.route.first t.route.second

abbrev equation {w : Site} (t : w.Prepared) : HistoryRAM.Equation where
  p := w.j.p
  V := w.j.V
  M := t.M
  G := t.route.cut.L.group
  H := t.route.cut.R.group
  A := t.route.cut.left
  B := t.route.cut.right
  R := t.model
  n := w.j.n
  t := t.initialRank
  f := t.first
  g := t.second
  T := t.route.answer

abbrev Request {w : Site} (t : w.Prepared) := t.equation.Request

namespace Request

structure Visible {α : Type} (Γ : Formula.Context α) (w : α → Site)
    (t : ∀ i, (w i).Prepared) (r : ∀ i, (t i).Request) : Prop where
  input : Prepared.Visible Γ w t
  a : Word Γ (fun i => matrix (t i).first.common (r i).a.list)
  b : Word Γ (fun i => matrix (t i).first.common (r i).b.list)
  y : Word Γ (fun i => vector (t i).first.common (r i).y.val)
  z : Word Γ (fun i => vector (t i).first.common (r i).z.val)
  u : Word Γ (fun i => vector (t i).first.common (r i).u.val)

structure Output {α : Type} (Γ : Formula.Context α) (w : α → Site)
    (t : ∀ i, (w i).Prepared) (r : ∀ i, (t i).Request) (v : ∀ i, (r i).Pair) : Prop where
  first : Word Γ (fun i => matrix (t i).first.common (v i).1.lifts.rows)
  second : Word Γ (fun i => matrix (t i).second.common (v i).2.lifts.rows)
  target : Word Γ (fun i => vector (t i).first.common ((r i).target (v i)).val)

end Request

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
