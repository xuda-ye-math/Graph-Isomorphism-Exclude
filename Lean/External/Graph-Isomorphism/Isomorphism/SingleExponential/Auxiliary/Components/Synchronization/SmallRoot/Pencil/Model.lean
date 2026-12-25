module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Demand
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilJob
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.MovingCost
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Movement
public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Natural

@[expose] public section

/-!
# The moving-center input on the derived deck
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open Double.Site Double.Site.Prepared
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job


variable {C : ℕ} {w : Site} {r : Hand} (x : SemisimpleCase C w r)

theorem radical_eq : Ring.jacobson (x.E.rules.K x.E.first) = ⊥ := by
  have := x.semisimple x.E.first
  exact IsSemisimpleRing.jacobson_eq_bot _

abbrev operators := x.a.q.pencils r x.E x.linear x.radical_eq
abbrev centers := centerDeck x.E x.a.q.gens x.a.q.top
abbrev occurrences := derivedDeck x.E x.a.q.gens x.a.q.top x.a.q.u x.a.q.faithful
abbrev base := deckBase x.occurrences
abbrev level := placed x.E x.a.q.gens x.a.q.top x.a.q.u x.a.q.faithful
abbrev rows := x.level.fiber (centerFiber x.E)

abbrev generators :=
  Covering.Movement.gens x.occurrences.action x.a.q.gens x.a.q.top x.base

theorem generated : listGroup x.generators = ⊤ :=
  Covering.Movement.gens_top _ _ _ _

def pencil : Arrows.RuleJob :=
  Arrows.Pencil.input x.a.q x.E x.rows x.generators x.level.fixes x.generated x.operators
    (x.rows.targets 1)

abbrev initial : x.occurrences.Index → x.pencil.V := source (centerFiber x.E) x.operators x.occurrences.rep
abbrev final : x.occurrences.Index → x.pencil.V := target (centerFiber x.E) x.operators x.occurrences.rep

theorem occurrences_bound : x.occurrences.size ≤ 2 ^ ((2*C+4)*w.j.degree) :=
  x.hu ((derivedDeck_bound x.E x.a.q.gens x.a.q.top x.a.q.u x.a.q.faithful).trans
    (Nat.mul_le_mul_left _ (centerStab_index_le x.E)))

theorem pencil_width : x.pencil.width ≤ 2 ^ ((2*C+8015)*w.j.degree) * allowance w := by
  have e : x.pencil.m = x.E.size :=
    (Fintype.card_fin _).symm.trans
      (finrank_eq_card_basis (x.a.q.localBasis r (x.E.c x.E.first)).2).symm
  apply x.hn (x.pencil.width_eq.trans (congrArg (_ * ·) e))
  exact (x.rows.space_bound x.operators).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (centerCount_le x.E)) _)

theorem read_initial (j : x.occurrences.Index) :
    x.pencil.anchor.read (x.initial j) = 1 :=
  (centerFiber x.E).point_value x.operators ((centerFiber x.E).sources (x.occurrences.rep j))

theorem read_final (j : x.occurrences.Index) :
    x.pencil.anchor.read (x.final j) = 1 :=
  (centerFiber x.E).point_value x.operators ((centerFiber x.E).targets (x.occurrences.rep j))

theorem proper : ∃ j, x.pencil.anchor.centralizer (x.initial j) ≠ ⊤ :=
  base_proper x.level (centerFiber x.E) x.operators (centerCount_pos x.E)

theorem retained :
    x.a.q.goal ⊆ x.level.chart.joint x.pencil.anchor.exactTest x.initial x.final :=
  keep x.level (centerFiber x.E) x.operators

end GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase
