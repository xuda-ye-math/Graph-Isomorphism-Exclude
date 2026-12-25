module

public import GITheory.Auxiliary.Radical.Translation

@[expose] public section

/-!
# Removing a discrepancy in the translation space

A solution modulo translations determines one linear right-hand side.
Its preimage gives a pair of coefficients 1+a and 1+b. This is a
correction at the identity label and preserves the first residue.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

variable {t : L.matched} (ht : t ∈ L.thin)

include ht in
theorem units [Finite M] : IsUnit (1+t.val.1) ∧ IsUnit (1+t.val.2) := by
  obtain ⟨ha,hb⟩ := (L.thin_iff _).mp ht
  exact ⟨(show IsNilpotent t.val.1 from ⟨_,jacobson_power_zero F ha le_rfl⟩).isUnit_one_add,
    (show IsNilpotent t.val.2 from ⟨_,jacobson_power_zero F hb le_rfl⟩).isUnit_one_add⟩

def translation [Finite M] (p b : Mˣ)
    (hp : p.val = 1+t.val.1) (hb : b.val = 1+t.val.2) : L.Translation t := by
  have h₁ : p.val ∈ L.first := hp.symm ▸ L.first.add_mem L.first.one_mem t.property.1
  have h₂ : b.val ∈ L.second := hb.symm ▸ L.second.add_mem L.second.one_mem t.property.2.1
  have he : L.before p.val = L.before b.val := by rw [hp,hb,map_add,map_add,t.property.2.2]
  let g : L.motions := ⟨(p,b),Normalizes.member h₁,Normalizes.member h₂,he⟩
  refine ⟨g,⟨h₁,h₂⟩,Units.ext ?_,hp,hb⟩
  change bar F p.val = 1
  rw [hp,map_add,map_one,bar_zero.mpr ((L.thin_iff t).mp ht).1,add_zero]

variable (g : L.motions) (x : L.U)

theorem hit_iff :
    L.offset g = L.cls x ↔ ∃ t ∈ L.thin, L.defect g + L.diff t - x ∈ L.lowerSpace := by
  rw [eq_comm,offset,L.cls_eq]
  constructor
  · intro h
    obtain ⟨a,ha,_,⟨r,hr,rfl⟩,e⟩ := Submodule.mem_sup.mp h
    have he : L.defect g + L.diff r - x = -a := by
      rw [show x = a + L.diff r + L.defect g from (eq_sub_iff_add_eq.mp e).symm]
      abel
    exact ⟨r,hr,he.symm ▸ L.lowerSpace.neg_mem ha⟩
  · rintro ⟨r,hr,h⟩
    have hr' : L.diff r ∈ L.thin.map L.diff := ⟨r,hr,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,L.lowerSpace.neg_mem h,_,hr',by abel⟩

theorem corrected {t : L.matched} (h : L.defect g + L.diff t - x ∈ L.lowerSpace)
    (z : L.Translation t) : L.defect (g*z.move) - x ∈ L.lowerSpace := by
  have he := L.lowerSpace.add_mem (z.add g) h
  rwa [sub_add_sub_cancel] at he

end Layer

end GI.Auxiliary.Radical
