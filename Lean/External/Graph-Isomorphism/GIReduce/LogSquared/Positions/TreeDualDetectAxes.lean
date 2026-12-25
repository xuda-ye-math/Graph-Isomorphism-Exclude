module

public import GIReduce.LogSquared.Positions.TreeDualDetectTransfer
public import GIReduce.LogSquared.Positions.TreeDualGenerate

@[expose] public section

/-! # An intrinsic description of the factors over a large projected site -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

variable [Finite G] {p r : ℕ} (k : High G p r)

def cover (i : k.I) : Lift k.projection (MonoidHom.mulSingle k.T i) :=
  Classical.choice (axes_exist k.onto i)

def axis (i : k.I) := (cover k i).L.map k.E.subtype

def axisEquiv (i : k.I) : (cover k i).L ≃* axis k i :=
  (cover k i).L.equivMapOfInjective _ k.E.subtype_injective

theorem axes : Components (sectionBits r) k.E (axis k) := by
  refine ⟨k.small,?_,?_,?_⟩
  · apply le_antisymm (iSup_le fun i => map_subtype_le (cover k i).L)
    have h : ⊤ ≤ (⨆ i, axis k i).comap k.E.subtype := by
      rw [← axes_generate k.central (cover k)]
      exact iSup_le fun i => map_le_iff_le_comap.mp (le_iSup (axis k) i)
    have e := map_le_iff_le_comap.mpr h
    rwa [Subgroup.map_top,subtype_range] at e
  · exact fun i => (lifted (cover k i) k.central (k.large i)).transfer (axisEquiv k i)
  · intro i j ne
    have hm := (cover k i).commute (cover k j) k.central (axes_commute i j ne)
    rintro _ ⟨x,hx,rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact congrArg k.E.subtype (mem_centralizer_iff.mp (hm hx) y hy)

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
