module

public import GITheory.Group.Simple.LocalLift

@[expose] public section

/-!
# Canonical lifts of a perfect quotient

For a subgroup mapping onto a perfect group take the intersection of
its normal subgroups that still map onto the quotient. This coincides
with any minimal normal lift. It behaves well under conjugation and
under restriction when the smaller subgroup retains the image.
-/

namespace GI.Simple

open Position LocalLift

variable {G T : Type*} [Group G] [Group T] (p : G →* T)

/-- This definition is total. The lift properties require full image. -/
def coreLift (A : Subgroup G) : Subgroup G :=
  sInf {B : Subgroup G | B ≤ A ∧ A ≤ Subgroup.normalizer (B : Set G) ∧ B.map p = ⊤}

namespace coreLift

variable {p} {A B : Subgroup G}

theorem le_of_full (hle : B ≤ A) (hn : A ≤ Subgroup.normalizer (B : Set G))
    (ho : B.map p = ⊤) : coreLift p A ≤ B := sInf_le ⟨hle,hn,ho⟩

theorem commutator_full [Group.IsPerfect T] (ha : A.map p = ⊤) (hb : B.map p = ⊤) :
    (⁅A,B⁆).map p = ⊤ := by
  rw [Subgroup.map_commutator, ha, hb, ← commutator_def, Group.IsPerfect.commutator_eq_top]

theorem mutual_full [Group.IsPerfect T] (ha : A.map p = ⊤) (hb : B.map p = ⊤)
    (h1 : A ≤ Subgroup.normalizer (B : Set G)) (h2 : B ≤ Subgroup.normalizer (A : Set G)) :
    (A ⊓ B).map p = ⊤ := by
  have hle : ⁅A,B⁆ ≤ A ⊓ B := le_inf
    (by rw [Subgroup.commutator_comm]; exact commutator_le_normalized h2)
    (commutator_le_normalized h1)
  exact top_unique ((commutator_full ha hb).symm.le.trans (Subgroup.map_mono hle))

variable [Finite G] [Group.IsPerfect T]

theorem of_lift (L : Lift (p.comp A.subtype)) : coreLift p A = ambient L := by
  refine le_antisymm (le_of_full (le L) (normalized L) (onto L)) (le_sInf ?_)
  rintro B ⟨hle,hn,ho⟩
  exact absorb L B ((le L).trans hn)
    (mutual_full ho (onto L) (hle.trans (normalized L)) ((le L).trans hn))

theorem spec (ha : A.map p = ⊤) :
    coreLift p A ≤ A ∧ A ≤ Subgroup.normalizer (coreLift p A : Set G) ∧
    (coreLift p A).map p = ⊤ := by
  have hs : Function.Surjective (p.comp A.subtype) := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.subtype_range, ha]
  obtain ⟨L⟩ := exists_lift hs
  rw [of_lift L]
  exact ⟨le L,normalized L,onto L⟩

theorem restrict (ha : A.map p = ⊤) (hle : B ≤ A)
    (ho : (coreLift p A ⊓ B).map p = ⊤) : coreLift p B ≤ coreLift p A := by
  have hn : B ≤ Subgroup.normalizer ((coreLift p A ⊓ B : Subgroup G) : Set G) := by
    apply Subgroup.le_normalizer_iff.mpr
    intro g hg x hx
    exact ⟨Subgroup.le_normalizer_iff.mp (spec ha).2.1 _ (hle hg) _ hx.1,
      B.mul_mem (B.mul_mem hg hx.2) (B.inv_mem hg)⟩
  exact (le_of_full inf_le_right hn ho).trans inf_le_left

theorem fixed (ha : A.map p = ⊤) (hle : B ≤ A) (ht : coreLift p A ≤ B) :
    coreLift p B = coreLift p A := by
  have hs (D : Subgroup G) (hd : D.map p = ⊤) : Function.Surjective (p.comp D.subtype) := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.subtype_range, hd]
  have hb : B.map p = ⊤ := top_unique ((spec ha).2.2.symm.le.trans (Subgroup.map_mono ht))
  obtain ⟨L⟩ := exists_lift (hs A ha)
  obtain ⟨K⟩ := exists_lift (hs B hb)
  rw [of_lift L] at ht
  rw [of_lift L,of_lift K]
  exact agree K L ((le K).trans hle) ht

end coreLift

end GI.Simple
