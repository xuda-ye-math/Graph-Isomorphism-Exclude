module

public import GIReduce.Abelian.Types.Ordinary.Quartic.PrincipalGeometry
public import GIReduce.Abelian.Types.Ordinary.Quartic.OrbitGeometry

@[expose] public section

/-!
# Actual labels in the two matching panels

The estimates use the dimension of the original affine leaf. In
particular the extra permutation points used by the orbit chart do
not add one matching row per point.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

attribute [local instance] typeFintype

private theorem row_ceiling :
    q.leaf.frame.dimension ≤ j.measure^(13*12) := by
  have hp : 0 < (j.single hd).measure := (by decide : 1 ≤ 16).trans q.leaf.size.large
  rw [pow_mul]
  exact q.leaf.size.dimension.trans ((Nat.pow_le_pow_right hp (by decide : 6 ≤ 12)).trans
    (Nat.pow_le_pow_left (j.single_size hd) _))

theorem principal_rows : Fintype.card (q.Label F) ≤ j.measure^(13*12) := by
  rw [← Nat.card_eq_fintype_card,← q.type_count F]
  exact (count_le q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive).trans q.row_ceiling

variable (w : q.leaf.job.Seed) (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f)

include hn in
theorem orbit_rows : Fintype.card (q.OrbitRows F w) ≤ j.measure^(13*12) := by
  change Fintype.card (Fin (w.orbitLayer (q.gamma F)).count) ≤ _
  rw [Fintype.card_fin]
  exact (w.orbit_count (q.gamma F) q.leaf.simple hn).trans q.row_ceiling

end GI.Faithful.Ordinary.Elementary.Task
