module

public import GIReduce.Table.Quartic.Labels

@[expose] public section

/-!
# Lifting the radical quotient to a presentation of larger class

The class parameter k of the presentation can exceed the image
parameter d. We give each marked point enough inert tags to force
the listed branch at threshold k. Only the point count uses that
threshold. The permutation orders remain bounded in terms of d.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Upper

open GI.Tables GI.Tables.Label GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {H : Type} [Group H] {d k l s : ℕ} {x : ImageTask d l}
    (D : Projection k s x.b H x.P) (hd : 5 ≤ d) (z : Radical.Done x (exponent d))

def layer := Copies.layer ((Labels.marks hd z).layer.comap D.project) (max k (width d))

theorem listed : ListedLayer (layer D hd z) k :=
  Copies.listed _ _ (le_max_left _ _) fun j =>
    (((Labels.marks hd z).layer.local_order D.project j).trans (Labels.order hd z j)).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem order (j : Fin (Labels.marks hd z).m) :
    Nat.card ((layer D hd z).children j).action.toPerm.range ≤ 2 ^ width d :=
  (Copies.order _ _ j).trans
    (((Labels.marks hd z).layer.local_order D.project j).trans (Labels.order hd z j))

def policy : Policy (layer D hd z) (width d) := .listed (order D hd z)

theorem positive : 1 ≤ (max k (width d) + 1) * (Labels.marks hd z).n :=
  Nat.mul_pos (Nat.succ_pos _) (Labels.positive hd z)

theorem kernel :
    (Copies.points ((Labels.marks hd z).points.comap D.project) (max k (width d))).toPerm.ker =
      z.base.group.comap D.project := by
  rw [Fixed.Quartic.Copies.kernel,← z.kernel_eq hd (Labels.trivial x) (Labels.trivial_ker z) 0]
  ext g
  rw [Subgroup.mem_comap,RightAction.ker_iff_fixed,RightAction.ker_iff_fixed]
  rfl

theorem invisible : D.project.ker ≤
    (Copies.points ((Labels.marks hd z).points.comap D.project) (max k (width d))).toPerm.ker := by
  rw [kernel]
  exact D.project.ker_le_comap _

end GI.Vector.Homogeneous.Terminal.Row.Upper
