module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformSparse
public import GITheory.Auxiliary.SingleExponential.Operators.Paths.NonuniformIdeals

@[expose] public section

/-!
# Diagonal coefficient matrices and their homogeneous ideals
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


theorem scalarZero :
    Word Γ (fun i => vector (r i).block (algebraMap (ZMod (r i).a.p) (r i).Op 0)) :=
  h.block.zero.congr fun i => congrArg (vector (r i).block) (map_zero _).symm

theorem scalarOne :
    Word Γ (fun i => vector (r i).block (algebraMap (ZMod (r i).a.p) (r i).Op 1)) :=
  h.block.one.congr fun i => congrArg (vector (r i).block) (map_one _).symm

theorem diagP (lam : ∀ i, ZMod (r i).a.p) (b : ∀ i, Corner (r i).u.2)
    (hl : Word Γ (fun i => vector (r i).block (algebraMap (ZMod (r i).a.p) (r i).Op (lam i))))
    (hb : Word Γ (fun i => vector (r i).ub.2 (b i))) :
    Word Γ (fun i => vector (r i).ambient ((r i).cell.diagP (lam i) (b i))) := by
  apply h.diagonal
  · exact fun _ _ _ ne => Matrix.diagonal_apply_ne' _ ne
  · exact hl.congr fun i => congrArg (vector (r i).block) (by simp only [CellInput.diagP, Matrix.diagonal_apply_eq]; rfl)
  intro β Δ e inc s hs
  have d := h.weaken inc
  exact (d.actBlock _ (d.pull s hs _ (hb.weaken inc))).congr fun i =>
    congrArg (vector (r (e i)).block) (by simp only [CellInput.diagP, Matrix.diagonal_apply_eq]; rfl)

theorem diagR (a : ∀ i, Corner (r i).v.2) (mu : ∀ i, ZMod (r i).a.p)
    (ha : Word Γ (fun i => vector (r i).vb.2 (a i)))
    (hm : Word Γ (fun i => vector (r i).block (algebraMap (ZMod (r i).a.p) (r i).Op (mu i)))) :
    Word Γ (fun i => vector (r i).ambient ((r i).cell.diagR (a i) (mu i))) := by
  apply h.diagonal
  · exact fun _ _ _ ne => Matrix.diagonal_apply_ne' _ ne
  · exact (h.actBlock a ha).congr fun i => congrArg (vector (r i).block)
      (by simp only [CellInput.diagR, Matrix.diagonal_apply_eq]; rfl)
  intro β Δ e inc s hs
  exact (hm.weaken inc).congr fun i =>
    congrArg (vector (r (e i)).block) (by simp only [CellInput.diagR, Matrix.diagonal_apply_eq]; rfl)

theorem spaceU :
    Subbasis Γ (fun i => (r i).ambient) (fun i => (r i).cell.spaceU) := by
  refine Eq.mpr (congrArg (Subbasis Γ (fun i => (r i).ambient))
    (funext fun i => (r i).cell.spaceU_kernel)) ?_
  exact kernel (CommonRAM.rightMult h.ambient _ (h.diagP _ _ h.scalarOne h.ub.zero))

theorem spaceL :
    Subbasis Γ (fun i => (r i).ambient) (fun i => (r i).cell.spaceL) := by
  refine Eq.mpr (congrArg (Subbasis Γ (fun i => (r i).ambient))
    (funext fun i => (r i).cell.spaceL_kernel)) ?_
  exact kernel (applyMap h.ambient (fun _ => .left) (Num.const _ (bit (Hand.left = Hand.right))) _
    (h.diagR _ _ h.vb.zero h.scalarOne))

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
