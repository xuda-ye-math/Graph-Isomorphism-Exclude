module

public import GIReduce.Bound.Height.Second.Correct
public import GIReduce.Bound.Height.Initial.Mass

@[expose] public section

/-!
# Charging the abelian remainder to the actual slot masses

The comparison acts on a quotient of the original abelian part.
For finite abelian groups the capped mass agrees with the uncapped
composition volume, so the product of the module orders is at most
two to twice the task mass.
-/

namespace GI.Height

theorem commutative_volume (G : Type) [Group G] [Finite G] [IsMulCommutative G] :
    volume G = mass G := by
  rcases subsingleton_or_nontrivial G with _ | _
  · rw [volume.zero,mass.zero]
  obtain ⟨N,_,_⟩ := exists_simple_quotient G
  have hnt : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
  have hlt : Nat.card N < Nat.card G := by
    simpa using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hnt)
  have := (QuotientGroup.mk'_surjective N).isMulCommutative
  have hp : (Nat.card (G ⧸ N)).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  rw [volume.quotient N,mass.quotient N,volume.simple (G ⧸ N),
    mass.prime (G := G ⧸ N) hp rfl,commutative_volume N]
termination_by Nat.card G
decreasing_by exact hlt

end GI.Height

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)

noncomputable abbrev abelianImage := (F.partSlice (some false)).factor F.leftover

theorem abelian_image_eq :
    ((F.partSlice none).group.map j.cover.project).map (lower _ F.leftover_full) =
      F.abelianImage := by
  let B := F.partSlice (some false)
  have he := (Subgroup.map_eq_bot_iff B.group).mpr B.pairMap_ker.ge
  change ((F.partSlice none).group.map j.cover.project).map (lower _ F.leftover_full) =
    (B.group ⊔ (F.partSlice none).group).map B.pairMap
  rw [Subgroup.map_sup,he,bot_sup_eq]
  exact Subgroup.map_map _ (lower _ F.leftover_full) j.cover.project

theorem abelian_mass : mass F.abelianImage ≤ F.taskMass := by
  rw [← F.abelian_image_eq]
  apply (mass.image _ (MonoidHom.subgroupMap_surjective _ _)).trans
  rw [mass.congr (F.partProduct none),mass.pi_family]
  exact Finset.sum_le_sum fun i _ => mass.mono _

theorem abelian_card : Nat.card F.abelianImage ≤ 2 ^ (2 * F.taskMass) := by
  have hc : IsMulCommutative F.abelianImage := F.leftover_abelian
  have h := (volume.bounds F.abelianImage).2
  rw [commutative_volume] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ F.abelian_mass))

theorem abelian_log : Nat.log 2 (Nat.card F.abelianImage) ≤ 2 * F.taskMass :=
  (Nat.log_mono_right F.abelian_card).trans_eq (Nat.log_pow (by decide) _)

end GI.Faithful.Ordinary.Frame
