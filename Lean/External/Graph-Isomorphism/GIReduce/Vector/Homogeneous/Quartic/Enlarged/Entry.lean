module

public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Profile
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Children

@[expose] public section

/-!
# The mass of one homogeneous call fits a single supporting slot

Choose one supporting slot of the requested simple type. The rounded
dimension of that type is paid by the elementary piece in this slot.
The estimate survives both ordinary sources and every later split.
It does not assert that the sum over all types fits in one slot.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F)

include hu ha in
theorem vector_local : q.vectorMass F ≤ 2 * F.maxLog := by
  let a := q.baseType F
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (q.weight F ha a 1).1
  have h := (q.occurs F ha a hu i hi).bound
  exact (Nat.mul_le_mul_right (Nat.clog 2 (B.characteristic U)) h).trans
    ((Slots.piece_bits (v := v) F B U q.entry.above i).trans
      (Nat.mul_le_mul_left _ ((mass.le_log _).trans
        ((Nat.log_le_clog _ _).trans (F.local_le i)))))

theorem compare_local (a : q.Label F) : (q.compareState F hu ha a).mass ≤ 2 * F.maxLog :=
  (q.compare_mass F hu ha a).le.trans (q.vector_local F hu ha)

theorem probe_local (a : q.Label F) : (q.probeState F hu ha a).mass ≤ 2 * F.maxLog :=
  (q.probe_mass F hu ha a).le.trans (q.vector_local F hu ha)

variable {l : Internal d} {R : Ordinary.Frame l}

theorem source_local (src : Source R F) (a : q.Label F) :
    (q.compareState F hu ha a).mass ≤ 2 * R.maxLog ∧
    (q.probeState F hu ha a).mass ≤ 2 * R.maxLog :=
  ⟨(q.compare_local F hu ha a).trans (Nat.mul_le_mul_left _ src.order),
   (q.probe_local F hu ha a).trans (Nat.mul_le_mul_left _ src.order)⟩

end GI.Faithful.Ordinary.Elementary.Task

namespace GI.Vector.Homogeneous.Relative

open GI.Vector.Homogeneous.Split GI.Abelian.Preliminary

variable {p d u w t r : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) [Fintype I]

include S in
theorem weights_local (i : I) (hx : A.profile.mass ≤ 2 * r) :
    total (blockWeights p u I) ≤ 2 * r :=
  (A.block_total S i).le.trans hx

variable [DecidableEq I] [DecidableEq P]

theorem child_local (i : I) (hx : A.profile.mass ≤ 2 * r) :
    (A.child S i).profile.mass ≤ 2 * r :=
  (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨i⟩)).trans
    ((A.child_mass S i).le.trans hx)

end GI.Vector.Homogeneous.Relative
