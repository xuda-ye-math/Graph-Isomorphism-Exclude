module
public import Mathlib.Tactic.Group

public import GITheory.LogSquared.Positions.DefectIndex

@[expose] public section

/-!
# Exact commutation of lifts is invariant under simultaneous conjugacy
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module
namespace Discrepancy
variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] [Group H]
    (ρ : ProjectiveRight F H V)

theorem cross {a b c d : H} (h : a*b = c*d) :
    ∃ z : Fˣ, ∀ x, ρ.act b (ρ.act a x) = (z : F) • ρ.act d (ρ.act c x) := by
  obtain ⟨v,hv⟩ := ρ.act_mul a b
  obtain ⟨w,hw⟩ := ρ.act_mul c d
  refine ⟨v⁻¹*w,fun x => ?_⟩
  rw [Units.val_mul,mul_smul,← hw,← h,hv,← mul_smul,Units.inv_mul,one_smul]

def Exact (a b : H) := ∀ x, ρ.act a (ρ.act b x) = ρ.act b (ρ.act a x)

theorem conjugate {a b : H} (he : Exact ρ a b) (g : H) :
    Exact ρ (g*a*g⁻¹) (g*b*g⁻¹) := by
  obtain ⟨v,hv⟩ := cross ρ (show g*a*g⁻¹*g = g*a by group)
  obtain ⟨w,hw⟩ := cross ρ (show g*b*g⁻¹*g = g*b by group)
  intro x
  apply (ρ.act g).injective
  rw [hv,hw,hw,hv,map_smul,map_smul,he,smul_comm]

variable (D K : Subgroup H) (sep : ∀ d ∈ D, ∀ k ∈ K, Commute d k)

def defect := pair (ρ.comap D.subtype) (ρ.comap K.subtype)
  (fun d k => cross ρ (sep d d.property k k.property).eq.symm)

def cut := (defect ρ D K sep).hom.ker.map D.subtype

theorem cut_iff (d : H) : d ∈ cut ρ D K sep ↔ d ∈ D ∧ ∀ k ∈ K, Exact ρ d k := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g.property,fun k hk => ((defect ρ D K sep).kernel g).mp hg ⟨k,hk⟩⟩
  · rintro ⟨hd,he⟩
    exact ⟨⟨d,hd⟩,((defect ρ D K sep).kernel _).mpr (fun k => he k k.property),rfl⟩

theorem normal [D.Normal] [K.Normal] : (cut ρ D K sep).Normal := by
  constructor
  intro d hd g
  obtain ⟨hd,he⟩ := (cut_iff ρ D K sep d).mp hd
  refine (cut_iff ρ D K sep _).mpr ⟨Subgroup.Normal.conj_mem d hd g,?_⟩
  intro k hk
  have h := conjugate ρ (he _ (Subgroup.Normal.conj_mem k hk g⁻¹)) g
  simpa only [inv_inv,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using h

end Discrepancy
end GI.LogSquared.Positions
end

