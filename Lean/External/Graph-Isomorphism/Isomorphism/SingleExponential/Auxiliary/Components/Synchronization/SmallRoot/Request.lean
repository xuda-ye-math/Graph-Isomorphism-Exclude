module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Batch
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.IdealRead
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Entries
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.FieldSides

@[expose] public section

/-!
# The smaller-alphabet job for one row and tail

Transport the source row and the row at the tail into the same
corner. The group acts only on the child positions. The common
right correction and the independent left corrections implement
the required simultaneous equality of left ideals.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Operators

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

open GI.Auxiliary.Normalization GI.Position.BudgetTest

variable {w : Site} {r : Hand} {a : Part w}

namespace IdealBatch

variable (x : IdealBatch a r)

abbrev origin := Tree.deckBase x.D
abbrev center := Tree.deckCenter x.A x.D x.origin
abbrev level := Tree.deckLevel x.A x.D x.le
abbrev relaxed := radicalDemand x.A x.hr
abbrev T := x.level.table x.relaxed.rules

theorem center_eq : x.center = x.A.c x.A.first := by
  change (a.q.side r).labels.act (x.A.c x.A.first) (x.D.rep x.origin) = _
  rw [origin,x.pin.unit,RightAction.act_one]

theorem width : (a.q.localBasis r x.center).1 = x.A.size := by
  rw [x.center_eq]
  have e := x.A.common x.A.first
  rw [finrank_eq_card_basis (a.q.localBasis r (x.A.c x.A.first)).2,Fintype.card_fin] at e
  exact e

theorem positive : 0 < (a.q.localBasis r x.center).1 := by
  have e := Module.finrank_pos (R := ZMod w.j.p) (M := Corner x.center)
  rw [finrank_eq_card_basis (a.q.localBasis r x.center).2, Fintype.card_fin] at e
  exact e

variable (i : x.D.Index) (t : Fin x.tails.length)

def input : IdealJob where
  p := w.j.p
  G := x.group
  X := Fin (x.three.domain x.d).card
  D := ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩
  π := Centers.action x.three x.H x.d
  inj := Centers.faithful x.three x.H x.d
  l := x.gens
  top := Centers.gens_top _ _ _ _ _
  C := Corner x.center
  m := (a.q.localBasis r x.center).1
  positive := x.positive
  b := (a.q.localBasis r x.center).2
  k := x.A.n
  nonempty := x.A.pos
  ρ := x.A.action.comap x.embed
  x := IdealRows.entry x.level x.origin x.A.rules (a.q.localBasis r) false (x.D.rep i)
  y := IdealRows.entry x.level x.origin x.A.rules (a.q.localBasis r) true (x.tails.get t)

theorem degree : (x.input i t).job.degree = (x.three.domain x.d).card :=
  ((x.input i t).degree).trans (Fintype.card_fin _)

theorem dimension : (x.input i t).job.dimension = x.A.n * (x.A.n * x.A.size) := by
  rw [IdealJob.dimension]
  exact congrArg (fun n => x.A.n * (x.A.n * n)) x.width

theorem field {b : w.x.K} (hb : b ∈ x.passive) (g : x.group) :
    b * x.embed g ∈ fieldStab (a.q.side r).motion x.center := by
  rw [x.center_eq]
  exact Subgroup.mul_mem _
    (side_le_fieldStab _ x.three.parts x.dᶜ _ hb.1)
    (side_le_fieldStab _ x.three.parts x.d _ ⟨g.val,g.property,rfl⟩)

theorem fixes {g : w.x.K} (hg : g ∈ x.D.J) :
    x.D.action.act x.origin g = x.origin :=
  (x.D.action.mem_stabilizer _ _).mp ((Tree.stabilizer_base x.pin.unit).symm ▸ hg)

theorem active_mem (g : x.group) : x.embed g ∈ x.D.J :=
  x.pin.active_le ⟨g.val,g.property,rfl⟩

theorem at_tail (j : x.D.Index) {b : w.x.K} (hb : b ∈ x.passive) (g : x.group) :
    (x.D.rep i)⁻¹ * (b * x.embed g * x.tails.get t) ∈ x.T i j ↔
      x.D.action.act x.origin (x.tails.get t) = j ∧ g ∈ (x.input i t).job.q.solutions := by
  have u := x.fixes (x.active_mem g)
  have e := x.fixes (x.D.J.mul_mem (x.pin.leaf_le hb.2) (x.active_mem g))
  have a₀ : x.D.action.act x.origin (x.D.rep i) = i := Tree.act_base_rep x.pin.unit i
  refine and_congr ?_ ?_
  · nth_rw 1 [← a₀]
    rw [← RightAction.act_mul, mul_inv_cancel_left, RightAction.act_mul, e]
  · have acts : ∀ z ∈ x.level.mem x.origin, x.A.action.act z (b * x.embed g) =
        x.A.action.act z (x.embed g) := fun z hz => by
          rw [RightAction.act_mul, x.pin.fixed b hb z hz]
    exact (IdealRows.match_row x.level x.origin x.A.rules (radicalAlgebra_ne_top_all x.A x.hr)
      a₀ u (mul_inv_cancel_left _ _) (x.field hb g) acts).trans
      ((x.input i t).solutions
        (IdealRows.presents_source x.level x.origin x.A.rules (a.q.localBasis r) (x.D.rep i))
        (IdealRows.presents_target x.level x.origin x.A.rules (a.q.localBasis r)
          (x.tails.get t)) g).symm

end IdealBatch

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
