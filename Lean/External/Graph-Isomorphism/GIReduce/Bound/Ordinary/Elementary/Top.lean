module

public import GIReduce.Bound.Ordinary.Elementary.Projection
public import GIReduce.Vector.Affine.Assembly.Pull

@[expose] public section

/-!
# Testing the part of a large equation below the top

Paired lifting on the top projection gives lifts and generators of
its kernel. The test for a trivial local image uses those generators
and the coordinate spanning list. Neither group is enumerated.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)

def liftTop (a : (q.top F).range) : q.leaf.frame.G :=
  (q.leaf.frame.lifts (q.top F)).pick a.val

theorem liftTop_exact (a : (q.top F).range) :
    (q.top F).rangeRestrict (q.liftTop F a) = a := by
  apply Subtype.ext
  apply (q.leaf.frame.lifts (q.top F)).maps
  rw [q.leaf.frame.generated,Subgroup.map_top]
  exact a.property

def gamma := q.leaf.frame.domain.reduce (q.leaf.frame.lifts (q.top F)).kernel

theorem gamma_generated : listGroup (q.gamma F) = (q.top F).ker := by
  rw [gamma,GI.Service.Domain.reduce_eq,Lifts.kernel_eq,q.leaf.frame.generated,top_inf_eq]

instance gamma_normal : (listGroup (q.gamma F)).Normal := by
  rw [q.gamma_generated F]
  infer_instance

theorem gamma_length : (q.gamma F).length ≤ (j.single hd).measure ^ 12 :=
  (q.leaf.frame.domain.reduce_bound _).trans
    ((Nat.pow_le_pow_left q.leaf.size.degree 2).trans_eq (pow_mul _ 6 2).symm)

def topOnly := q.leaf.frame.linearTest (q.gamma F)

theorem topOnly_iff : q.topOnly F ↔ Kills q.leaf.frame.action (q.top F).ker := by
  rw [topOnly,Frame.linearTest_iff,q.gamma_generated]

theorem trivial_iff : q.topOnly F ↔ q.localImage F = ⊥ := by
  rw [topOnly_iff,localImage,Subgroup.map_eq_bot_iff,MonoidHom.ker_rangeRestrict]
  exact ⟨fun h g hg => (q.leaf.frame.action.left_eq_one _).mpr (h g hg),
    fun h g hg => (q.leaf.frame.action.left_eq_one _).mp (h hg)⟩

theorem local_core (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F) :
    w.core ≤ q.localImage F :=
  w.core_le q.leaf.simple hn _ (fun h => ha ((q.topOnly_iff F).mpr h))

end GI.Faithful.Ordinary.Elementary.Task
