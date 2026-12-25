module

public import GIMachine.Auxiliary.SingleExponential.Double.Route
public import GIReduce.Auxiliary.Common.Initial
public import GIReduce.Auxiliary.Common.Driver

@[expose] public section

/-!
# Beginning and restarting the spanning history

The history uses the explicit regular algebra from the successful
projection and retains the two original lists. Proper questions at
any restart follow the same true-label route as an initial failure.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open GI.Auxiliary.Common.Regular

namespace Site

variable (w : Site)

structure Prepared where
  route : w.Route
  common : route.Common

inductive Progress (Z : Type*)
  | terminal (r : w.x.Restriction)
  | probe (p : w.Probe)
  | done (value : Z)

def Route.beginAt {w : Site} (z : w.Route) : w.Progress w.Prepared :=
  match z.project.1 with
  | .empty he => .terminal (w.reject (z.cut.empty he))
  | .left t => .probe (z.first t)
  | .right t => .probe (z.second t)
  | .common t => .done ⟨z,t⟩

def start (normal : Forest.Displayed w.x) : w.Progress w.Prepared :=
  match w.route normal with
  | .inl r => .terminal r
  | .inr z => z.beginAt

namespace Prepared

variable {w} (h : w.Prepared)

abbrev M := h.common.data.M
abbrev basis := h.common.basis w.j.b w.leftBasis.2
abbrev initialRank := h.basis.1
abbrev model := h.common.model w.j.b w.leftBasis.2
abbrev first := h.common.leftEnd w.j.b w.leftBasis.2 w.rightBasis.2
abbrev second := h.common.rightEnd w.j.b w.leftBasis.2 w.rightBasis.2

theorem strict : h.initialRank < w.j.dimension := h.route.strict h.common

theorem finite : Finite h.M := h.common.finite
theorem based : Module.Finite (ZMod w.j.p) h.M := Module.Finite.of_basis h.basis.2

attribute [local instance] GI.Auxiliary.Projection.Common.finite

abbrev Ready := Record.Ready h.first h.second h.route.answer

def initial : h.Ready := h.common.ready w.j.b w.leftBasis.2 w.rightBasis.2

theorem labels : h.route.answer = h.route.cut.relabel ⁻¹' w.goal :=
  (h.route.cut.exact w.source w.target).trans (congrArg (h.route.cut.relabel ⁻¹' ·) w.exact)

private theorem subrank {F M : Type*} [Field F] [Ring M] [Algebra F M] {n : ℕ}
    (b : Basis (Fin n) F M) (C : Subalgebra F M) : finrank F C ≤ n := by
  let _ := Module.Finite.of_basis b
  have le : finrank F C ≤ finrank F M := Submodule.finrank_le C.toSubmodule
  rwa [finrank_eq_card_basis b,Fintype.card_fin] at le

def Smaller {F M : Type*} [Field F] [Ring M] [Algebra F M] {n : ℕ}
    (_ : Basis (Fin n) F M) (m : ℕ) := ∀ C : Subalgebra F M, finrank F C < m

private theorem all_smaller {F M : Type*} [Field F] [Ring M] [Algebra F M] {n m : ℕ}
    (b : Basis (Fin n) F M) (e : n < m) : Smaller b m :=
  fun C => Nat.lt_of_le_of_lt (subrank b C) e

theorem dimension : Smaller (F := ZMod w.j.p) (M := h.M) h.basis.2 w.j.dimension :=
  all_smaller (F := ZMod w.j.p) (M := h.M) h.basis.2 h.strict

theorem left_order (r : h.Ready) : r.2.val.first.pairs.map Prod.fst = h.route.cut.L.list :=
  r.2.val.left

theorem right_order (r : h.Ready) : r.2.val.second.pairs.map Prod.fst = h.route.cut.R.list :=
  r.2.val.right

abbrev Restart (r : h.Ready) := Record.Restart h.first h.second h.route.answer r.1

abbrev Visit (Z : Type*) := Record.Visit h.first h.second h.route.answer Z

variable {Z : Type*} (visit : h.Visit Z)

def run :=
  let _ := h.based
  Record.drive visit h.initial

theorem bound : (h.run visit).visits ≤ w.j.dimension := by
  let _ := h.based
  exact (Record.visits visit h.initial).trans h.strict

def finish : w.Progress Z := by
  cases (h.run visit).output with
  | done z => exact .done z
  | empty he => exact .terminal (w.reject (h.route.cut.empty he))
  | proper t =>
    change h.route.Left ⊕ h.route.Right at t
    exact .probe (t.elim h.route.first h.route.second)

end Prepared

end Site

end GI.RAM.Auxiliary.SingleExponential.Double
