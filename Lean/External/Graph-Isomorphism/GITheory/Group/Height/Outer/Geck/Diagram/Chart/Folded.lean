module

public import GITheory.Group.Height.Outer.Geck.Diagram.Ordered.Fixed
public import GITheory.Group.Height.Outer.Geck.Diagram.Chart.Coordinates
public import GITheory.Group.Height.Outer.Geck.Diagram.Chart.Transfer
public import GITheory.Group.Height.Outer.Geck.Diagram.Reps.Flip
public import GITheory.Group.Height.Outer.Geck.Weyl.FixedCells

@[expose] public section

/-!
# The fixed Bruhat cells and the two ordered coordinate systems
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    [Fintype ι] [P.IsReduced] [Finite K] {e : ℕ}
    (ht : TwistedType b e) (D : Diagram b) (τ : RingAut K)

def foldedUpperOrder :
    RootOrder (foldedDatum D τ).X (foldedDatum D τ).pos (foldedDatum D τ).U where
  roots := Ordered.blocks D
  nodup := Ordered.nodup_blocks D
  mem := Ordered.mem_blocks D
  le _ hi := (foldedDatum D τ).X_le_U hi
  exists_factor _ hg :=
    Ordered.fixed_parts ht D τ (folded_U_le D τ hg) (folded_U_le_fixed D τ hg).2
  unique := fun hf hf' he => Ordered.unique_parts ht D (fun i => (hf i).1)
    (fun i => (hf' i).1) he

def foldedLowerOrder :
    RootOrder (foldedDatum D τ).X (fun O => ¬(foldedDatum D τ).pos O)
      (foldedDatum D τ).opposite := by
  let n := (folded_flip ht D τ).choose
  have hx := (folded_flip ht D τ).choose_spec
  exact (foldedUpperOrder ht D τ).transfer (MulAut.conj n.val) ((foldedDatum D τ).σ n)
    (fun O => (not_congr (hx.1 O)).trans not_not) ((folded_action D τ).action n) hx.2

include ht

theorem folded_fixed : (foldedDatum D τ).Fixed (fixedGroup D τ) where
  N_le := inf_le_right
  X_le _ := inf_le_right
  cells g hg := by
    rw [folded_U_eq ht D τ]
    exact fixed_cells_of_twist D τ g hg
  representatives := folded_representatives ht D τ

end GI.Geck.Bruhat
end
