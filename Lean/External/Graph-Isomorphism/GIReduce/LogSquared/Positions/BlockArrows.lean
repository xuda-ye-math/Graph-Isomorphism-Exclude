module

public import GIReduce.LogSquared.Positions.BlockCenters

@[expose] public section

/-!
# All realizable center identifications form a torsor when the pair is reachable
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy
variable {F H I : Type} [Field F] [Group H]
variable (D : Centers F H I) (i j : I)

def available (a : Iso D i j) := ∃ g, ∃ h : D.W.act i g = j, D.arrow i j g h = a

theorem arrow_inverse (g : H) (hg : D.W.act i g = j) :
    D.arrow j i g⁻¹ ((D.W.act_eq_iff _ _ _).mp hg) = (D.arrow i j g hg).symm := by
  have h := D.compose i j i g g⁻¹ hg ((D.W.act_eq_iff _ _ _).mp hg)
  simp only [mul_inv_cancel,D.one] at h
  ext y
  obtain ⟨x,rfl⟩ := (D.arrow i j g hg).surjective y
  rw [AlgEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun h x).symm

variable {i j} {a t : Iso D i j}

theorem relative (ha : available D i j a) (ht : available D i j t) :
    a.trans t.symm ∈ (stabilizerMap D i).range := by
  obtain ⟨g,hg,rfl⟩ := ha
  obtain ⟨r,hr,rfl⟩ := ht
  have hf := (D.W.act_eq_iff _ _ _).mp hr
  have hm : D.W.act i (g*r⁻¹) = i := by rw [D.W.act_mul,hg,hf]
  refine ⟨⟨(g*r⁻¹)⁻¹,(D.W.act_eq_iff _ _ _).mp hm⟩,?_⟩
  simp only [stabilizerMap,MonoidHom.coe_mk,OneHom.coe_mk,inv_inv]
  rw [← arrow_inverse D i j r hr]
  exact D.compose i j i _ _ hg hf

theorem extend_arrow (ht : available D i j t) (s : (stabilizerMap D i).range) :
    available D i j (s.val.trans t) := by
  obtain ⟨g,rfl⟩ := (stabilizerMap D i).rangeRestrict_surjective s
  obtain ⟨r,hr,rfl⟩ := ht
  have hf := (D.W.act_eq_iff i i _).mp g.property
  exact ⟨g.val⁻¹*r,by rw [D.W.act_mul,hf,hr],D.compose i i j _ _ hf hr⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

