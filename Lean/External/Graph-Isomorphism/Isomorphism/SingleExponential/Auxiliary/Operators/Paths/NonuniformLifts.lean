module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformSparse
public import Isomorphism.SingleExponential.Auxiliary.Basis.Ring

@[expose] public section

/-!
# Generator lifts by moving and weighting the arrival blocks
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

attribute [local irreducible] vertexNum pairDeck pairAt standardBasis Row.block

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r)
include h


variable (k : ∀ i, (r i).K) (hk : Scan.Table Γ (fun i => (r i).q.u (k i).val))
include hk

theorem moved (s : ∀ i, (r i).Opt)
    (hs : Num Γ (fun i => ((r i).a.idx.symm (s i).val).val)) :
    Num Γ (fun i => ((r i).a.idx.symm ((r i).cell.optPerm (k i) (s i)).val).val) := by
  refine ((numberedVertexActionRAM h.given).act
    (fun i => (r i).a.idx.symm (s i).val) hs (fun i => (k i).val) hk).congr ?_
  intro i
  rw [Task.idx, qVNum_eq, vertexNum_symm_act]
  rfl

theorem blockPerm (x : ∀ i, (r i).Pos)
    (hx : Num Γ (fun i => ((r i).code (x i)).val)) :
    Num Γ (fun i => ((r i).code ((r i).cell.blockPerm (k i) (x i))).val) := by
  refine h.byBlock x hx (fun i y => ones ((r i).code ((r i).cell.blockPerm (k i) y)).val)
    (Num.const Γ 0) ?_
  intro β Δ e inc s hs
  have d := h.weaken inc
  have u := d.moved (fun i => k (e i)) (hk.weaken inc) s hs
  exact (Num.const _ 1).add (d.number _ u)

theorem pEntry (x : ∀ i, (r i).Pos)
    (hx : Num Γ (fun i => ((r i).code (x i)).val)) :
    Word Γ (fun i => vector (r i).block ((r i).cell.pEntry (k i) (x i)).val) := by
  refine h.byBlock x hx (fun i y => vector (r i).block ((r i).cell.pEntry (k i) y).val)
    h.block.one ?_
  intro β Δ e inc s hs
  have d := h.weaken inc
  let w := fun i => (r (e i)).cell.weightV (s i) (k (e i)).val
  have cost := d.cost s hs false (fun i => (k (e i)).val) (hk.weaken inc)
  have inv := BasisRAM.inverse d.vb w (d.pull s hs _ cost)
  exact d.block.mul _ _ (d.actBlock _ inv) (d.liftBlock _ (hk.weaken inc))

theorem liftP :
    Word Γ (fun i => vector (r i).ambient ((r i).cell.liftP (k i)).val) := by
  refine h.sparse _ (fun i => (r i).cell.blockPerm (k i))
    (fun i z => ((r i).cell.pEntry (k i) z).val) ?_ ?_ ?_
  · intro i x
    simp only [CellInput.liftP, monomialUnit, monomial, ↓reduceIte]
  · intro i x y ne
    exact ite_eq_right ne
  · intro β Δ e inc x hx
    have d := h.weaken inc
    exact ⟨d.blockPerm _ (hk.weaken inc) x hx, d.pEntry _ (hk.weaken inc) x hx⟩

theorem liftR :
    Word Γ (fun i => vector (r i).ambient ((r i).cell.liftR (k i)).val) := by
  refine h.sparse _ (fun _ => id) (fun i z => ((r i).cell.rEntry (k i) z).val) ?_ ?_ ?_
  · intro i x
    exact ite_eq_left rfl
  · intro i x y ne
    exact ite_eq_right ne
  · intro β Δ e inc x hx
    have d := h.weaken inc
    refine ⟨hx, d.byBlock x hx (fun i y => vector (r (e i)).block
      ((r (e i)).cell.rEntry (k (e i)) y).val) (d.liftBlock _ (hk.weaken inc)) ?_⟩
    intro γ Θ g j s hs
    exact (d.weaken j).block.one

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
