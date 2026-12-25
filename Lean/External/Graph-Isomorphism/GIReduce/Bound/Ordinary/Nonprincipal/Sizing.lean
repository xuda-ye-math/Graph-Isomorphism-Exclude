module

public import GIReduce.Bound.Ordinary.Nonprincipal.Auxiliary
public import GIReduce.Bound.Ordinary.Linear.Cases
public import GIReduce.Bound.Height.Second.Abelian

@[expose] public section

/-!
# The size of any elementary equation in the certified interval

This estimate uses the subquotient map stored on the leaf and the
two interval endpoints. It holds for every such equation, whether
or not a preceding dialogue ever asks for it.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

theorem order_interval (hl : (F.partSlice (some false)).group ≤ B.group)
    (ht : U.group ≤ F.leftover.group) :
    Nat.card q.leaf.frame.V ≤ 2 ^ (2*F.taskMass) := by
  have hw := Stairs.width_mono (F.partSlice (some false)) B U F.leftover hl v.strict.le ht
  rw [Slice.width_eq _ _ (hl.trans (v.strict.le.trans ht))] at hw
  have hp := Nat.card_le_card_of_surjective q.leaf.source.project q.leaf.source.onto
  have hi : Nat.card q.leaf.source.part ≤ Nat.card q.entry.frame.V :=
    Nat.card_le_card_of_injective _ (Subtype.val_injective)
  exact hp.trans (hi.trans (q.entry.order.le.trans (hw.trans F.abelian_card)))

theorem dimension_interval (hl : (F.partSlice (some false)).group ≤ B.group)
    (ht : U.group ≤ F.leftover.group) :
    q.leaf.frame.dimension ≤ 2*F.taskMass := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ (q.order_interval F hl ht)
  rw [q.order]
  exact Nat.pow_le_pow_left v.prime.two_le _

theorem orbitMass_interval (hl : (F.partSlice (some false)).group ≤ B.group)
    (ht : U.group ≤ F.leftover.group) (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) :
    q.orbitMass F w ≤ 4*F.taskMass := by
  have hm := q.orbitMass_le F w hn
  have hc := Nat.clog_le_of_le_pow (q.order_interval F hl ht)
  omega

end GI.Faithful.Ordinary.Elementary.Task
