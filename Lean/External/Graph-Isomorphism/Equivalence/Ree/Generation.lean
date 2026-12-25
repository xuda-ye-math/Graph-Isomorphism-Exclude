module

public import Equivalence.Ree.Words

@[expose] public section

/-!
# Generation in the short representation

We compare the two generated groups by testing containment in an arbitrary
subgroup of the target. This proves surjectivity separately from faithfulness.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag

section Transport

variable {G H : Type} [Group G] [Group H] {D : Subgroup G} (φ : D →* H)

def pull (S : Subgroup H) : Subgroup G := (S.comap φ).map D.subtype

theorem mem_pull (S : Subgroup H) (x : D) :
    x.val ∈ pull φ S ↔ φ x ∈ S := by
  constructor
  · rintro ⟨y, hy, he⟩
    have h : y = x := Subtype.ext he
    exact h ▸ (show φ y ∈ S from hy)
  · exact fun hx => ⟨x, hx, rfl⟩

def generatedEquiv (hi : Function.Injective φ) {A : Subgroup G} {B : Subgroup H}
    (h : ∀ S : Subgroup H, A ≤ pull φ S ↔ B ≤ S) : A ≃* B := by
  have hab := (h B).mpr le_rfl
  have ha : A ≤ D := hab.trans (Subgroup.map_subtype_le _)
  have he : (A.subgroupOf D).map φ = B := by
    apply le_antisymm
    · exact Subgroup.map_le_iff_le_comap.mpr fun x hx => (mem_pull φ B x).mp (hab hx)
    · apply (h _).mp
      intro x hx
      exact (mem_pull φ _ ⟨x, ha hx⟩).mpr ⟨⟨x, ha hx⟩, hx, rfl⟩
  exact (Subgroup.subgroupOfEquivOfLe ha).symm.trans
    (((A.subgroupOf D).equivMapOfInjective φ hi).trans (MulEquiv.subgroupCongr he))

end Transport

section Orbit

variable {t : ReeTag} {K : Type} [Field K] [Finite K] [CharP K t.prime] {a : ℕ}

theorem orbit_mem (j : Fin t.fixedOrbitCount) :
    (orbitLift t K j).val ∈ t.reeGamma K a := by
  rw [orbitLift_val]
  exact (canonicalRep_fixedOrbitElement_mem_reeGamma_inf (K := K) (a := a) j).1

/-- Once the representative lies in the target, the negative subgroup
lies in it by conjugation. -/
theorem block_le {S : Subgroup (ModGL t.tag K)} (j : Fin t.fixedOrbitCount)
    (hw : (orbitLift t K j).val ∈ S) (hu : t.reeFixedOrbitUnipotent K a j ≤ S) :
    t.reeLocalBlock K a j ≤ S := by
  refine sup_le hu ?_
  rw [orbitLift_val] at hw
  intro x hx
  have he := map_conj_reeFixedOrbitNegUnipotent (K := K) (a := a) j
  have hm := hu (he ▸ Subgroup.mem_map_of_mem _ hx :
    (MulAut.conj (canonicalRep (coxeterSystem t.tag) K (t.fixedOrbitElement j))) x ∈
      t.reeFixedOrbitUnipotent K a j)
  rw [MulAut.conj_apply] at hm
  simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
    S.mul_mem (S.mul_mem (S.inv_mem hw) hm) hw

end Orbit

end GI.Equivalence.Ree
