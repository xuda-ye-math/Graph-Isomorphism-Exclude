module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformLinear

@[expose] public section

/-!
# The full pair table and its proper equalizer demand

The table is full precisely when every row accepts the identity target
and each source generator. In that case take the deterministic witnessed
demand on the whole orbit, retaining the quadratic dimension estimate.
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

attribute [local irreducible] vertexNum

namespace Task

variable (a : Task)

abbrev Full := PairTableFull a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens
  a.start.1 a.start.2 a.q.top a.n

theorem first : ∃ k, a.row k = (a.v, a.u) :=
  pairAt_first a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2 a.q.top

theorem trans : ∀ i j, ∃ g, a.deck.action.act i g = j :=
  pairDeck_trans a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2 a.q.top

theorem pos : 0 < a.deck.size :=
  pairDeck_size_pos a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2 a.q.top

theorem moves : ∀ i g, a.N.pairAction.act (a.row i) g = a.row (a.deck.action.act i g) :=
  pairAt_equivariant a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2 a.q.top

theorem side (i : a.deck.Index) : (a.row i).1.1 = a.v.1 :=
  pairAt_side a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2 a.q.top i

theorem full_iff : a.Full ↔ GI.Matches a.deck.action
    (fun i j => a.D.pairTable a.n (a.row i) (a.row j)) = Set.univ :=
  pairTableFull_iff a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens
    a.start.1 a.start.2 a.q.top a.n a.coherent

variable (h : a.Full) (d : Hand) (e : a.v.1 = d)

def ask : a.q.DemandAt d :=
  pairDemandWith a.hf a.w a.D a.coherent a.q.localBasis
    a.pos a.deck.action a.trans d a.row (fun j => (a.side j).trans e) a.moves a.first.choose
    (by rw [a.first.choose_spec]; exact a.unequal) (a.full_iff.mp h)

theorem ask_eq : a.ask h a.v.1 rfl =
    pairDemandDet a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2
      a.q.top a.n a.q.localBasis a.coherent a.unequal h := by
  unfold ask pairDemandDet
  rfl

theorem paid : (a.ask h d e).Paid a.s (a.m - 1) := by
  subst d
  rw [a.ask_eq]
  let A := pairDemandDet a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2
    a.q.top a.n a.q.localBasis a.coherent a.unequal h
  have small :=
    pairDemandDet_two_le a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2
      a.q.top a.n a.q.invariant a.q.x.property a.q.localBasis a.coherent a.unequal h
  have bound :=
    pairDemandDet_sq_bound a.q.aBasis.2 a.q.bBasis.2 a.hf a.w a.q.gens a.start.1 a.start.2
      a.q.top a.n a.q.invariant a.q.x.property a.q.localBasis a.coherent a.unequal a.smaller h
  have space := a.q.rank.le.trans a.cap.space
  change A.Paid a.s (a.m - 1)
  exact A.paid_sq A.first
    ((Nat.le_mul_of_pos_left A.size (by decide : 0 < 2)).trans (small.trans space))
    (bound.trans (Nat.pow_le_pow_left space _))

def selected : PathAnswer a.q a.m := .selected a.v.1 (a.ask h _ rfl) (a.paid h _ rfl)

theorem selected_eq : a.selected h = .selected d (a.ask h d e) (a.paid h d e) := by
  subst d
  rfl

end Task

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem Seen.one {r : α → Row} (h : Seen Γ r) :
    Scan.Table Γ (fun i => (r i).q.u 1) :=
  Word.congr (Scan.Table.identity h.given.degree) fun i => by simp only [map_one]

theorem Seen.allTests {r : α → Row} (h : Seen Γ r) :
    Num Γ (fun i => bit (1 ∈ (r i).D.pairSolutions (r i).n (r i).v (r i).u true ∧
      ∀ g ∈ (r i).q.gens, g ∈ (r i).D.pairSolutions (r i).n (r i).v (r i).u false)) := by
  let l := fun i => (r i).q.gens
  let m := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := fun i => (r i).q.u) h.given.labels
  have hg := Atom.Probe.entries (l := l) (f := fun i => (r i).q.u)
    h.given.labels h.given.degree
  have hw := (h.liftFin m).passes false (fun z => (l z.1).get z.2) hg
  have ha := allFin (P := fun i j => (l i).get j ∈
    (r i).D.pairSolutions (r i).n (r i).v (r i).u false) hn hw
  refine bit_and (h.passes true (fun _ => 1) h.one) (ha.congr fun i => congrArg bit (propext ?_))
  constructor
  · intro k g hg'
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg'
    exact k j
  · exact fun k j => k _ (List.get_mem _ j)

def Row.good (r : Row) :=
  1 ∈ r.D.pairSolutions r.n r.v r.u true ∧
    ∀ g ∈ r.q.gens, g ∈ r.D.pairSolutions r.n r.v r.u false

theorem Task.full_rows (a : Task) : (∀ j : a.deck.Index, Row.good ⟨a,j⟩) ↔ a.Full := by
  refine forall_congr' fun j => ?_
  unfold Row.good
  rw [Row.v_def, Row.u_def]
  exact Iff.rfl

theorem fullBit (h : Given Γ a) : Num Γ (fun i => bit (a i).Full) := by
  let m := fun i => (a i).deck.size
  let r : (Σ i, Fin (m i)) → Row := fun z => ⟨a z.1, z.2⟩
  have u : Seen (Γ.bindFin m) r :=
    ⟨h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩, Num.finIndex Γ m⟩
  exact (allFin (Γ := Γ) (k := m) (P := fun i j => Row.good ⟨a i,j⟩)
    (deckDisplay h).size u.allTests).congr fun i => congrArg bit (propext (a i).full_rows)

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
