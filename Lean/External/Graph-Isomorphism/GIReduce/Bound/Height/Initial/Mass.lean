module

public import GIReduce.Bound.Ordinary.Enlarge.Label
public import GIReduce.Bound.Ordinary.Product

@[expose] public section

/-!
# Initial mass and permutation sections of a frame

All local factors are filled independently by the kernel. Their
composition masses therefore fit the logarithmic size of a single
subgroup of the represented cover, without an extra slot factor.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height

variable {d : ℕ} {j : Internal d} (F : Frame j)

theorem part_perm_section (i : Fin F.m) :
    IsSection (Equiv.Perm (Fin j.degree)) (F.Part i) :=
  IsSection.of_maps (j.cover.group.subtype.comp F.kernel.subtype)
    (j.cover.group.subtype_injective.comp F.kernel.subtype_injective)
    (F.factor i).rangeRestrict (F.factor i).rangeRestrict_surjective

theorem taskMass_power : 2 ^ F.taskMass ≤ Nat.card j.cover.denote := by
  apply le_trans _ F.project.range.card_le_card_group
  rw [F.product_card,taskMass,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => mass.two_pow (F.Part i)

theorem taskMass_log : F.taskMass ≤ j.logOrder :=
  (Nat.le_log_of_pow_le (by decide : 1 < 2) F.taskMass_power).trans (Nat.log_le_clog _ _)

theorem taskMass_degree : F.taskMass ≤ j.degree^2 :=
  F.taskMass_log.trans j.logOrder_le

theorem taskMass_measure : F.taskMass ≤ j.measure^2 :=
  F.taskMass_log.trans j.logOrder_le_measure

end GI.Faithful.Ordinary.Frame
