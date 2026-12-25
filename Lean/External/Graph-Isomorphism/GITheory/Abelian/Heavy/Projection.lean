module

public import GITheory.Abelian.Heavy.Accept

@[expose] public section

/-!
# Perfect groups over a minimal normal image

Conjugation on the image detects conjugation on the perfect subgroup
when the projection kernel centralizes it. The same argument applies
both to a chief section and to the radical-free quotient.
-/

namespace GI.Abelian.Heavy

open Subgroup Function

variable {K Q : Type} [Group K] [Group Q] {E : Subgroup K}
    {M : Subgroup Q} [M.Normal] {f : K →* Q}

theorem perfect_minimum (hm : MinimalNormal M) (hna : ¬ IsMulCommutative M) :
    Group.IsPerfect M := by
  rw [Subgroup.isPerfect_iff]
  exact (hm.minimal ⁅M,M⁆ inferInstance (commutator_le_left _ _)).resolve_left
    (mt commutator_self_eq_bot_iff.mp hna)

theorem derived_le {F N : Subgroup K} [F.Normal] [N.Normal]
    (hc : f.ker ≤ centralizer (F : Set K)) (hle : F.map f ≤ N.map f) : ⁅F,F⁆ ≤ N := by
  have le := map_le_iff_le_comap.mp hle
  rw [comap_map_eq] at le
  apply (commutator_mono_left le).trans
  rw [commutator_sup_right, commutator_eq_bot_iff_le_centralizer.mpr hc, sup_bot_eq]
  exact commutator_le_left _ _

theorem separation_of_minimal [E.Normal] [Group.IsPerfect E]
    (hf : Surjective f) (hm : MinimalNormal M) (he : E.map f = M)
    (hc : f.ker ≤ centralizer (E : Set K)) (N : Subgroup K) (hn : N.Normal) :
    E ≤ N ∨ N ≤ centralizer (E : Set K) := by
  have normal := (inferInstance : ⁅E,N⁆.Normal).map f hf
  have le : ⁅E,N⁆.map f ≤ M := (map_mono (commutator_le_left E N)).trans he.le
  rcases hm.minimal _ normal le with zero | full
  · right
    have step : ⁅⁅E,N⁆,E⁆ = ⊥ :=
      commutator_eq_bot_iff_le_centralizer.mpr (((Subgroup.map_eq_bot_iff _).mp zero).trans hc)
    have step' : ⁅⁅N,E⁆,E⁆ = ⊥ := by rw [commutator_comm N E, step]
    have done := commutator_commutator_eq_bot_of_rotate step step'
    rw [commutator_eq_self, commutator_comm E N, commutator_eq_bot_iff_le_centralizer] at done
    exact done
  · left
    have large : E.map f ≤ N.map f :=
      he.le.trans (full.ge.trans (map_mono (commutator_le_right _ _)))
    exact commutator_eq_self.symm.le.trans (derived_le hc large)

theorem center_equiv (hm : MinimalNormal M) (hna : ¬ IsMulCommutative M)
    (he : E.map f = M) (hc : f.ker ≤ centralizer (E : Set K)) :
    Nonempty ((E ⧸ center E) ≃* M) := by
  let q := f.subgroupMap E
  have hq := f.subgroupMap_surjective E
  have hz : center (E.map f) = ⊥ := by rw [he]; exact hm.center_eq_bot hna
  have ker : q.ker = center E := by
    apply le_antisymm
    · intro x hx
      have k : x.val ∈ f.ker := MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
      exact mem_center_iff.mpr fun y => Subtype.ext
        (mem_centralizer_iff.mp (hc k) _ y.property)
    · intro x hx
      apply MonoidHom.mem_ker.mpr
      apply mem_bot.mp
      rw [← hz, mem_center_iff]
      intro y
      obtain ⟨z,rfl⟩ := hq y
      rw [← map_mul, ← map_mul, mem_center_iff.mp hx z]
  refine ⟨(QuotientGroup.congr _ _ (MulEquiv.refl E) ?_).trans
    ((QuotientGroup.quotientKerEquivOfSurjective q hq).trans (MulEquiv.subgroupCongr he))⟩
  rw [ker]
  exact Subgroup.map_id _

end GI.Abelian.Heavy
