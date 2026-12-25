module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformCell

@[expose] public section

/-!
# Reduction of a proper pair table to block comparisons

A cell uses a transporter to its target column and solves over the
stabilizer of its row. With only one row, reindex the stabilizer by the
original group and take the identity transporter.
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

abbrev T : Table a.G a.deck.Index :=
  fun i j => a.D.pairTable a.n (a.row i) (a.row j)

abbrev atRow (i : a.deck.Index) : Row := ⟨a,i⟩

theorem mem (i j : a.deck.Index) (g : a.G) :
    g ∈ a.T i j ↔ a.deck.action.act i g = j ∧
      g ∈ a.D.pairSolutions a.n (a.atRow i).v (a.atRow i).u true := by
  rw [Row.v_def, Row.u_def]
  have h : Function.Injective a.row :=
    pairAt_injective a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2 a.q.top
  exact and_congr_left' ((iff_of_eq (congrArg (· = a.row j) (a.moves i g))).trans h.eq_iff)

theorem valid : Compatible a.deck.action a.T where
  moves i j g h := ((a.mem i j g).mp h).1
  ternary i i' j j' _ _ _ hg hh hk :=
    (a.D.pairTable_compatible a.coherent).ternary
      (i := a.row i) (i' := a.row i') (j := a.row j) (j' := a.row j') hg hh hk

theorem keep : a.q.goal ⊆ Matches a.deck.action a.T := by
  intro g hg j
  have h : g ∈ a.N.solutions true := (solutions_target a.hf a.w).symm ▸ hg
  obtain ⟨c,hc⟩ := h
  exact ⟨a.moves j g, _, _, a.D.pairPass_of_satisfies hc _ _⟩

theorem proper (h : ¬ a.Full) : Matches a.deck.action a.T ≠ Set.univ := mt a.full_iff.mpr h

abbrev offset (i j : a.deck.Index) : a.G :=
  Movement.representative a.deck.action a.trans a.q.gens a.q.top i j

abbrev datum (i j : a.deck.Index) : Components.Request a.p a.G :=
  ⟨(a.atRow i).K, Movement.gens a.deck.action a.q.gens a.q.top i,
    Movement.gens_top a.deck.action a.q.gens a.q.top i, (a.atRow i).plane (a.offset i j)⟩

theorem cell_exact (i j : a.deck.Index) :
    (fun g : (a.datum i j).K => g.val * a.offset i j) '' (a.datum i j).B.goal = a.T i j := by
  let r := a.atRow i
  let z := a.offset i j
  have e : a.deck.action.act i z = j :=
    Movement.moves a.deck.action a.trans a.q.gens a.q.top i j
  ext g
  rw [a.mem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hfix : a.deck.action.act i k.val = i := k.property
    exact ⟨by rw [a.deck.action.act_mul, hfix]; exact e, (r.goal z k).mp hk⟩
  · rintro ⟨hg, hsol⟩
    have hk : g * z⁻¹ ∈ r.K := by
      change a.deck.action.act i (g * z⁻¹) = i
      rw [a.deck.action.act_mul, hg]
      exact (a.deck.action.act_eq_iff ..).mp e
    refine ⟨⟨_, hk⟩, (r.goal z _).mpr ?_, inv_mul_cancel_right _ _⟩
    simpa only [inv_mul_cancel_right] using hsol

def board (h : ¬ a.Full) : Board a.q where
  n := a.deck.size
  action := a.deck.action
  T := a.T
  valid := a.valid
  keep := a.keep
  proper := a.proper h
  datum := a.datum
  offset := a.offset
  exact := a.cell_exact

theorem price (h : ¬ a.Full) (ht : 2 ≤ a.deck.size) : (a.board h).Price a.m where
  ht := ht
  small i j := by
    change a.deck.size * ((a.atRow i).plane (a.offset i j)).dimension ^ 2 ≤ a.m ^ 2
    rw [Row.dimension]
    exact a.cost_sq
  room i j := (a.atRow i).room (a.offset i j)

abbrev baseRow := a.atRow ⟨0,a.pos⟩

variable (ht : ¬ 2 ≤ a.deck.size)

include ht in
theorem single (i j : a.deck.Index) : i = j :=
  Fin.ext (by
    have hi : i.val < a.deck.size := i.isLt
    have hj : j.val < a.deck.size := j.isLt
    omega)

def includeAll : a.G →* a.baseRow.K :=
  (MonoidHom.id a.G).codRestrict a.baseRow.K (fun _ => a.single ht _ _)

def singlePlane : Plane a.p a.G :=
  Plane.reindex a.baseRow.cell (a.baseRow.plane 1) (a.includeAll ht)

theorem single_goal : (a.singlePlane ht).goal = Matches a.deck.action a.T := by
  ext g
  refine (Plane.reindex_goal a.baseRow.cell (a.baseRow.plane 1) (a.includeAll ht) g).trans ?_
  refine (a.baseRow.goal 1 (a.includeAll ht g)).trans ?_
  change g * 1 ∈ a.D.pairSolutions a.n a.baseRow.v a.baseRow.u true ↔ _
  rw [mul_one]
  constructor
  · intro hg j
    rw [a.single ht j ⟨0,a.pos⟩, a.mem]
    exact ⟨rfl,hg⟩
  · intro hg
    exact ((a.mem _ _ g).mp (hg ⟨0,a.pos⟩)).2

def fixed (h : ¬ a.Full) : FixedCase a.q a.m where
  B := a.singlePlane ht
  keep := a.keep.trans (a.single_goal ht).symm.subset
  proper := fun e => a.proper h ((a.single_goal ht).symm.trans e)
  smaller := (a.baseRow.dimension 1).le.trans_lt
    (a.cost_le.trans_lt (Nat.sub_lt a.baseRow.positive (by decide)))

open scoped Classical in
def reduce (h : ¬ a.Full) : PathAnswer a.q a.m :=
  if e : 2 ≤ a.deck.size then .board (a.board h) (a.price h e) else .fixed (a.fixed e h)

open scoped Classical in
def run : PathAnswer a.q a.m :=
  if h : a.Full then a.selected h else a.reduce h

end Task

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
