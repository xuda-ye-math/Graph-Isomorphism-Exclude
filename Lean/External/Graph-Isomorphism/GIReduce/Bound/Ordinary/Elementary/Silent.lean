module

public import GIReduce.Vector.Affine.Factors.System

@[expose] public section

/-!
# The full linear kernel after a visible perfect chief section

The search initially certifies silence only on the lower denominator.
A commutator argument extends that conclusion to the whole linear
kernel. The visible perfect image then lies in every nontrivial
normal subgroup of the linear image.
-/

namespace GI.Vector.Affine.Job.Seed

open Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)

theorem commute_of_inf (J : Subgroup N.G) [J.Normal] (h : w.U ⊓ J ≤ w.B) :
    CommuteOn N.action x.f w.U J := by
  apply w.silent.commutes x.cocycle
  intro a ha g hg
  rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (h (commutator_le_inf w.U J (commutator_mem_commutator ha hg)))

include w in
theorem linear_silent (hs : N.action.Simple) : Silent N.action x.f N.action.left.ker := by
  have ht : Kills N.action N.action.left.ker := fun g hg => (N.action.left_eq_one g).mp hg
  refine ⟨ht,fun g hg => noFixed hs w.active _ ?_⟩
  intro a ha
  have he := (w.commute_of_inf _ w.kernel.le).equation x.cocycle ha hg
  rw [ht g hg,sub_self] at he
  exact sub_eq_zero.mp he

abbrev core : Subgroup N.action.left.range := w.U.map N.action.left.rangeRestrict

instance coreNormal : w.core.Normal :=
  (inferInstance : w.U.Normal).map _ N.action.left.rangeRestrict_surjective

theorem core_nontrivial : w.core ≠ ⊥ := by
  intro h
  have hk : w.U ≤ N.action.left.rangeRestrict.ker := (Subgroup.map_eq_bot_iff _).mp h
  rw [MonoidHom.ker_rangeRestrict] at hk
  exact w.active fun g hg => (N.action.left_eq_one g).mp (hk hg)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)
include hs hn

theorem core_le (J : Subgroup N.G) [J.Normal] (h : ¬ Kills N.action J) :
    w.core ≤ J.map N.action.left.rangeRestrict := by
  have hne : ¬ w.U ⊓ J ≤ w.B := fun he =>
    noncommuting x.cocycle hn (noFixed hs w.active) (semisimple_normal hs J) (noFixed hs h)
      (w.commute_of_inf J he)
  have hg := w.chief.gap ((w.U ⊓ J) ⊔ w.B) inferInstance le_sup_right
    (sup_le inf_le_left w.chief.strict.le)
  have hu := hg.resolve_left fun he => hne (le_sup_left.trans he.le)
  rw [core,map_le_iff_le_comap,comap_map_eq,MonoidHom.ker_rangeRestrict]
  exact hu.ge.trans (sup_le_sup inf_le_right (w.kernel.ge.trans inf_le_right))

theorem core_le_normal (K : Subgroup N.action.left.range) [K.Normal] (h : K ≠ ⊥) :
    w.core ≤ K := by
  let J := K.comap N.action.left.rangeRestrict
  have he : J.map N.action.left.rangeRestrict = K :=
    map_comap_eq_self_of_surjective N.action.left.rangeRestrict_surjective _
  have ha : ¬ Kills N.action J := by
    intro hk
    apply h
    rw [← he,Subgroup.map_eq_bot_iff,MonoidHom.ker_rangeRestrict]
    exact fun g hg => (N.action.left_eq_one g).mpr (hk g hg)
  exact (w.core_le hs hn J ha).trans he.le

theorem minimal_core : MinimalNormal w.core := by
  refine ⟨w.core_nontrivial,fun J _ h => ?_⟩
  by_cases he : J = ⊥
  · exact Or.inl he
  · exact Or.inr (le_antisymm h (w.core_le_normal hs hn J he))

theorem unique_core (K : Subgroup N.action.left.range) [K.Normal] (h : MinimalNormal K) :
    K = w.core :=
  ((h.minimal _ inferInstance (w.core_le_normal hs hn K h.nontrivial)).resolve_left
    w.core_nontrivial).symm

end GI.Vector.Affine.Job.Seed
