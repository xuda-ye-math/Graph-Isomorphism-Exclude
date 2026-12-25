module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformPick
public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformFix

@[expose] public section

/-!
# The displayed pair orbit

Compute two successive point stabilizers, then the cosets of their
intersection. Each representative transports the oriented pair to the
corresponding row. Arrival sets on different rows are in bijection.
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

variable {α β : Type} {Γ : Context α} {Δ : Context β}

theorem deckDisplay {a : α → Task} (h : Given Γ a) :
    CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (a i).deck) := by
  obtain ⟨hx, hy⟩ := startNum h
  have act := numberedVertexActionRAM h
  have h₁ := fixList act (fun i => (a i).q.faithful) h.degree
    (fun i => (a i).q.gens) h.labels (fun i => (a i).start.1) hx
  have h₂ := fixList act (fun i => (a i).q.faithful) h.degree
    (fun i => pairStab1 (a i).q.aBasis.2 (a i).q.bBasis.2 (a i).q.gens (a i).start.1)
    h₁ (fun i => (a i).start.2) hy
  have v := vertexCountNum h
  exact CoverRAM.build (fun i => (a i).q.u) (fun i => (a i).q.faithful)
    (fun i => (a i).q.gens) (fun i => (a i).q.top)
    (fun i => (a i).N.pairAction.stabilizer ((a i).v, (a i).u))
    (fun i => pairStabList (a i).q.aBasis.2 (a i).q.bBasis.2 (a i).q.gens
      (a i).start.1 (a i).start.2)
    (fun i => pairStabList_eq (a i).q.aBasis.2 (a i).q.bBasis.2 (a i).hf (a i).w
      (a i).q.gens (a i).start.1 (a i).start.2 (a i).q.top)
    (b := fun i => (a i).V ^ 2)
    (fun i => pairStab_index_le (a i).q.aBasis.2 (a i).q.bBasis.2 (a i).hf (a i).w
      (a i).start.1 (a i).start.2)
    h.degree ((v.mul v).congr fun _ => (sq _).symm) h.labels h₂

/-- One row of the transported pair table. -/
abbrev Row := Σ a : Task, a.deck.Index

namespace Row

variable (r : Row)

abbrev a := r.1
abbrev k := r.2
abbrev q := r.a.q
abbrev N := r.a.N
abbrev D := r.a.D
abbrev n := r.a.n
def v := (r.a.row r.k).1
def u := (r.a.row r.k).2
theorem v_def : r.v = (r.a.row r.k).1 := rfl
theorem u_def : r.u = (r.a.row r.k).2 := rfl

attribute [irreducible] v u

abbrev Opt := r.N.Arrival r.n r.v r.u
abbrev vb := qVBasis r.q r.v
abbrev ub := qVBasis r.q r.u

theorem v_eq : r.v = r.N.ρ.act r.a.v (r.a.deck.rep r.k) := r.v_def
theorem u_eq : r.u = r.N.ρ.act r.a.u (r.a.deck.rep r.k) := r.u_def

def shift : r.N.Arrival r.n r.a.v r.a.u ≃ r.Opt :=
  Network.Arrival.bijection r.v_eq.symm r.u_eq.symm

theorem nonempty : Nonempty r.Opt :=
  (r.N.arrival_nonempty r.D r.a.unequal).map r.shift

theorem card : Nat.card r.Opt = Nat.card (r.N.Arrival r.n r.a.v r.a.u) :=
  Nat.card_congr r.shift.symm

end Row

/-- The comparison and the index of an arbitrary pair in its orbit. -/
structure Seen (Γ : Context α) (r : α → Row) : Prop where
  given : Given Γ (fun i => (r i).a)
  index : Num Γ (fun i => (r i).k.val)

namespace Seen

variable {r : α → Row} (h : Seen Γ r)
include h

theorem weaken {e : β → α} (inc : Inclusion Γ Δ e) : Seen Δ (fun i => r (e i)) :=
  ⟨h.given.weaken inc, h.index.weaken inc⟩

theorem liftFin (m : α → ℕ) : Seen (Γ.bindFin m) (fun z => r z.1) :=
  h.weaken ⟨some,fun _ _ => rfl⟩

theorem depth : Num Γ (fun i => (r i).n) :=
  stageNum h.given (fun i => (r i).a.hf) (fun i => (r i).a.he) (fun i => (r i).a.bad)

theorem rep : Scan.Table Γ (fun i => (r i).q.u ((r i).a.deck.rep (r i).k)) :=
  (deckDisplay h.given).rep _ h.index

theorem first : Num Γ (fun i => ((r i).a.idx.symm (r i).v).val) := by
  have act := numberedVertexActionRAM h.given
  apply (act.act (fun i => (r i).a.start.1) (startNum h.given).1
    (fun i => (r i).a.deck.rep (r i).k) h.rep).congr
  intro i
  apply congrArg Fin.val
  apply ((r i).a.idx.eq_symm_apply).mpr
  rw [Task.idx, qVNum_eq, vertexNum_act, Row.v_def]
  rfl

theorem second : Num Γ (fun i => ((r i).a.idx.symm (r i).u).val) := by
  have act := numberedVertexActionRAM h.given
  apply (act.act (fun i => (r i).a.start.2) (startNum h.given).2
    (fun i => (r i).a.deck.rep (r i).k) h.rep).congr
  intro i
  apply congrArg Fin.val
  apply ((r i).a.idx.eq_symm_apply).mpr
  rw [Task.idx, qVNum_eq, vertexNum_act, Row.u_def]
  rfl

theorem vb : Nonunit.Visible Γ (fun i => (r i).vb.2) :=
  vertexCornerRing h.given (fun i => (r i).v)
    (vertexSideOf h.given _ h.first) (vertexCenterOf h.given _ h.first)

theorem ub : Nonunit.Visible Γ (fun i => (r i).ub.2) :=
  vertexCornerRing h.given (fun i => (r i).u)
    (vertexSideOf h.given _ h.second) (vertexCenterOf h.given _ h.second)

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
