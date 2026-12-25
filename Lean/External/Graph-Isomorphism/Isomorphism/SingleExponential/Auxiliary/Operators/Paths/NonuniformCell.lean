module

public import GIMachine.Auxiliary.SingleExponential.Operators.Paths.Plane
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformDemand

@[expose] public section

/-!
# A block comparison for each transported pair

Only the two endpoints are stabilized. Although a translated pair need
not itself exhibit a discrepancy, the arrival sets correspond and its
first corner has the same dimension. The original discrepancy therefore
pays for every translated comparison.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum pairDeck pairAt

namespace Task

variable (a : Task)

abbrev options := a.N.Arrival a.n a.v a.u
abbrev cost := Nat.card a.options * finrank (ZMod a.p) (Corner a.v.2)

theorem width : finrank (ZMod a.p) a.q.V ≤ a.m - 1 := a.q.rank.le.trans a.cap.space

theorem count_le : Nat.card a.options ≤ a.m - 1 := by
  let _ : Module.Finite (ZMod a.p) a.W := Module.Finite.of_finite
  exact (arrival_card_le_finrank a.q.invariant a.q.x.property
    a.hf a.w a.D a.coherent a.unequal).trans a.width

theorem cost_le : a.cost ≤ a.m - 1 := by
  let _ : Module.Finite (ZMod a.p) a.W := Module.Finite.of_finite
  exact (option_le_finrank a.q.invariant a.q.x.property
    a.hf a.w a.D a.coherent a.unequal).trans a.width

theorem cost_sq : a.deck.size * a.cost ^ 2 ≤ a.m ^ 2 := by
  let _ : Module.Finite (ZMod a.p) a.W := Module.Finite.of_finite
  have he : a.deck.size = Nat.card (a.N.pairOrbit (a.v, a.u)) :=
    pairDeck_size_eq a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2 a.q.top
  rw [he]
  exact (pair_option_sq_le a.q.invariant a.q.x.property a.hf a.w a.D a.coherent
    a.unequal a.smaller).trans (Nat.pow_le_pow_left (a.width.trans (Nat.sub_le ..)) 2)

end Task

namespace Row

variable (r : Row)

abbrev K := r.a.deck.action.stabilizer r.k

theorem fixes : r.K ≤ r.N.pairAction.stabilizer (r.v,r.u) := by
  rw [r.v_def, r.u_def, Prod.mk.eta]
  exact (pairAt_stabilizer r.q.aBasis.2 r.q.bBasis.2 r.a.hf r.a.w r.q.gens
    r.a.start.1 r.a.start.2 r.q.top r.k).le

def cell : CellInput r.q.P r.q.R r.q.x.val r.q.y.val :=
  ⟨r.a.hf, r.a.w, r.n, r.D, r.a.coherent, r.v, r.u, r.nonempty, r.K, r.fixes⟩

abbrev base := standardBasis r.q.ambient.2 (SideSpace r.q.P r.q.R r.v)

def plane (z : r.a.G) : Plane r.a.p r.K :=
  cellPlane r.cell r.options r.base.2 r.vb.2 r.ub.2 z

theorem goal (z : r.a.G) (g : r.K) :
    g ∈ (r.plane z).goal ↔ g.val * z ∈ r.D.pairSolutions r.n r.v r.u true :=
  cellPlane_goal r.cell r.options r.base.2 r.vb.2 r.ub.2 z g

theorem dimension (z : r.a.G) : (r.plane z).dimension = r.a.cost := by
  have hd : finrank (ZMod r.a.p) (Corner r.v.2) =
      finrank (ZMod r.a.p) (Corner r.a.v.2) :=
    (r.N.M.pull r.v_eq.symm).toLinearEquiv.finrank_eq
  exact (cellPlane_dimension r.cell r.options r.base.2 r.vb.2 r.ub.2 z).trans
    (congrArg₂ (· * ·) r.card hd)

theorem count_le : Nat.card r.Opt ≤ r.a.m - 1 := r.card.le.trans r.a.count_le

theorem positive : 0 < r.a.m :=
  r.pos.trans_le (r.count_eq.le.trans (r.count_le.trans (Nat.sub_le ..)))

theorem room (z : r.a.G) : (r.plane z).ambient.1 ≤ r.a.m ^ 12 :=
  cellPlane_room r.cell r.options r.base.2 r.vb.2 r.ub.2 z r.positive
    (r.q.width.le.trans r.a.room) r.count_le

end Row

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
