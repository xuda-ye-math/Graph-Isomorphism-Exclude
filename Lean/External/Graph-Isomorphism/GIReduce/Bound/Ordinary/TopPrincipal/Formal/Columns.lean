module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

@[expose] public section

/-!
# Computing the formal tensor operator from its local matrices

Each entry is a product of local entries with a permuted source
multi-index. The evaluator below uses just finite products and sums.
Its correctness is independent of how the local matrices were found.
-/

namespace GI.Vector.Coordinates.TensorMotion

open Equiv Module PiTensorProduct
open scoped TensorProduct

variable {F X H : Type} [Field F] [Fintype X] [Group H]
    {κ : X → Type} (σ : Perm X) (a : ∀ i, κ i → κ (σ i) → F)

/-- Output rows are indexed first, then input columns. -/
def entry (r s : ∀ i, κ i) : F := ∏ i, a i (r i) (s (σ i))

def applyEntries [Fintype (∀ i, κ i)] (v : (∀ i, κ i) → F) (r : ∀ i, κ i) : F :=
  ∑ s, v s * entry σ a r s

def numberedEntry {n : ℕ} (e : (∀ i, κ i) ≃ Fin n) (r s : Fin n) : F :=
  entry σ a (e.symm r) (e.symm s)

noncomputable section

variable {W : X → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H) (b : ∀ i, Basis (κ i) F (W i)) (g : H)

def localMatrix (i : X) (r : κ i) (s : κ (M.π g i)) : F :=
  (b i).repr (M.lift g i (b _ s)) r

theorem entry_eq (r s : ∀ i, κ i) :
    (Basis.piTensorProduct b).repr (M.operator g (Basis.piTensorProduct b s)) r =
      entry (M.π g) (M.localMatrix b g) r s := by
  rw [Basis.piTensorProduct_apply,M.pure,Basis.piTensorProduct_repr_tprod_apply]
  rfl

theorem numberedEntry_eq {n : ℕ} (e : (∀ i, κ i) ≃ Fin n) (r s : Fin n) :
    let B := (Basis.piTensorProduct b).reindex e
    B.repr (M.operator g (B s)) r = numberedEntry (M.π g) (M.localMatrix b g) e r s := by
  dsimp only
  rw [Basis.repr_reindex_apply,Basis.reindex_apply]
  exact M.entry_eq b g _ _

theorem applyEntries_eq [Fintype (∀ i, κ i)] (z : ⨂[F] i, W i) (r : ∀ i, κ i) :
    let B := Basis.piTensorProduct b
    B.repr (M.operator g z) r = applyEntries (M.π g) (M.localMatrix b g) (B.repr z) r := by
  let B := Basis.piTensorProduct b
  have he : M.operator g z = ∑ s, B.repr z s • M.operator g (B s) := by
    simpa only [map_sum,map_smul] using congrArg (M.operator g) (B.sum_repr z).symm
  change B.coord r (M.operator g z) = _
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [map_smul,smul_eq_mul,Basis.coord_apply]
    exact congrArg (fun u => B.repr z s * u) (M.entry_eq b g r s)

end
end GI.Vector.Coordinates.TensorMotion
