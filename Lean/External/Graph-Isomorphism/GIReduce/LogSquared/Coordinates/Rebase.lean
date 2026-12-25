module

public import GIReduce.LogSquared.Coordinates.Refine

@[expose] public section

/-!
# One representative table reused through arbitrary slot identifications
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

namespace LineTable

variable {W Z : Type} [AddCommGroup W] [Module E W] [AddCommGroup Z] [Module E Z]
    (A : LineTable E V) (i : W ≃ₗ[E] V) (k : Z ≃ₗ[E] V)

def along : LineTable E W where
  vectors := A.vectors.map i.symm
  forms := A.forms.map i.dualMap
  source := A.source.image i.symm.toLinearMap i.symm.surjective
  target := A.target.image i.dualMap.toLinearMap i.dualMap.surjective
  nonzero := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact fun he => A.nonzero g hg (i.dualMap.injective (he.trans (map_zero _).symm))
  distinct := by
    change (Twist.Data.project E (A.forms.map i.dualMap)).Nodup
    rw [project_image]
    exact A.distinct.map (Submodule.map_injective_of_injective i.dualMap.injective)

theorem along_length : (A.along i).forms.length = A.forms.length := List.length_map i.dualMap

theorem along_read (a : (A.along i).Index) :
    ∃ b : A.Index, ∀ x, (A.along i).read a x = A.read b (i x) := by
  have ha := (A.along i).forms.get_mem a
  obtain ⟨f,hf,he⟩ := List.mem_map.mp ha
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hf
  refine ⟨b,fun x => ?_⟩
  exact (LinearMap.congr_fun he x).symm

theorem along_cover (b : A.Index) :
    ∃ a : (A.along i).Index, ∀ x, (A.along i).read a x = A.read b (i x) := by
  have ha : i.dualMap (A.read b) ∈ (A.along i).forms := List.mem_map_of_mem (A.forms.get_mem b)
  obtain ⟨a,he⟩ := List.mem_iff_get.mp ha
  exact ⟨a,fun x => LinearMap.congr_fun he x⟩

theorem rebase (e : W ≃ₗ[E] Z) {d : V ≃ₗ[E] V} (h : A.Compatible A d)
    (c : E) (hc : ∀ x, k (e x) = c • d (i x)) :
    (A.along i).Compatible (A.along k) e := by
  intro a
  obtain ⟨b,hb⟩ := A.along_read i a
  obtain ⟨b',hb'⟩ := h b
  obtain ⟨a',ha'⟩ := A.along_cover k b'
  refine ⟨a',fun x hx => ?_⟩
  rw [hb] at hx
  rw [ha',hc,map_smul,hb' _ hx,smul_zero]

end LineTable

end GI.LogSquared.Coordinates

