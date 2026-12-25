module

public import Isomorphism.Enumeration.Chief.Rows.Masks
public import GITheory.Bound.Enumeration.Scale

@[expose] public section

/-!
# Computing the binomial factor in the choice of width

Counting the masks of weight `t` also covers `t > n`, in which case
the stable filter returns the empty list.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula

theorem choose_num {α : Type} {Γ : Context α} {n t d : α → ℕ}
    (hn : Num Γ n) (ht : Num Γ t) (hw : Num Γ (fun i => GI.Enumeration.workScale (d i)))
    (hle : ∀ i, n i ≤ d i) : Num Γ (fun i => (n i).choose (t i)) := by
  have cap : ∀ i, 2 ^ n i ≤ GI.Enumeration.workScale (d i) := fun i =>
    Nat.pow_le_pow_right (by decide) ((hle i).trans
      (Nat.le_mul_of_pos_right _ (Scales.mk (d i)).r_pos))
  exact (Masks.count hn hw cap ht).congr fun _ =>
    GI.Vector.Coordinates.Decompose.Effective.Binary.labels_length _ _

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers
