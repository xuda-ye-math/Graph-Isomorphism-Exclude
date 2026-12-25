module

public import GIReduce.LogSquared.Positions.ChartHeavy

@[expose] public section

/-!
# Total dimension and index charged to the original weight and position budget
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable [Fintype ι]

theorem packed_dim : (Band.packed (band D η)).dimensions ≤ LinearLayout.mass A w := by
  rw [Band.dimension]
  let c := fun x : Light A w u => A.color x.val
  have he : ∑ i, (cells A w u i).card * w i = ∑ x : Light A w u, w (c x) := by
    rw [← Finset.sum_fiberwise Finset.univ c (fun x => w (c x))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_congr rfl (g := fun _ => w i) (fun x hx =>
      congrArg w (Finset.mem_filter.mp hx).2),Finset.sum_const,smul_eq_mul]
    rfl
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    Nat.mul_le_mul_left (cells A w u i).card (dimension D i))) (he.le.trans ?_)
  exact Finset.sum_le_sum_of_injOn (fun x : Light A w u => x.val)
    Subtype.val_injective.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
    (fun _ _ _ => Nat.zero_le _)

theorem light_dim (hu : Fintype.card X ≤ u) :
    (modules D η).dimensions ≤ u + LinearLayout.mass A w := by
  rw [modules,Band.dimensions]
  exact Nat.add_le_add (card_light hu) (packed_dim D η)

def rate := 2*Upper.fixedRate + 245

theorem cost (hu : Fintype.card X ≤ u) :
    bill (heavy D η fixedNames) (modules D η) (Light A w u) ≤
      rate*(LinearLayout.mass A w + u) := by
  have h := Nat.add_le_add (heavy_dim D η fixedNames) (light_dim D η hu)
  have hx := card_light (A := A) (w := w) hu
  rw [bill,rate,add_mul]
  apply Nat.add_le_add
  · refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_left _ (hx.trans (Nat.le_add_left _ _))

end Chart

end Mixed
end GI.LogSquared.Positions
end

