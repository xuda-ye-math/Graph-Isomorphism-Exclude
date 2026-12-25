module

public import GIReduce.LogSquared.Coordinates.SliceFrame

@[expose] public section

/-! # Prime-field measurements on the simple column module -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open Module GI.FiniteAlgebra
namespace Corners
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]


namespace Slice.Column
variable {s : Slice E V} (t : s.Column)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) E V]
    (b : Coordinates (ZMod p) (End E V))

def probes : Coordinates (ZMod p) V where
  gens := t.sample b
  tests := b.tests.map fun w => w.comp (t.encode.restrictScalars (ZMod p))
  spans := by
    let L := (LinearMap.applyₗ (R := E) (M := V) (M₂ := V) t.value).restrictScalars (ZMod p)
    change rowSpan (ZMod p) (b.gens.map L) = ⊤
    rw [Coordinates.rowSpan_image,b.spans,Submodule.map_top,LinearMap.range_eq_top]
    exact fun x => ⟨t.encode x,t.eval x⟩
  separates x h := by
    apply t.injective
    rw [map_zero]
    exact b.separates _ fun w hw => h _ (List.mem_map.mpr ⟨w,hw,rfl⟩)

def orderedBasis : Basis (Fin (finrank E V)) E V :=
  (t.basis b).reindex (finCongr (by rw [finrank_eq_card_basis (t.basis b),Fintype.card_fin]))

theorem columns :
    (Coordinates.fromBasis (t.orderedBasis b)).gens.map t.encode =
      ExtensionRows.select E (b.gens.map (fun x => x * s.proj)) := by
  have he : (Coordinates.fromBasis (t.orderedBasis b)).gens = List.ofFn (t.basis b) := by
    let h : (ExtensionRows.select E (t.sample b)).length = finrank E V := by
      rw [finrank_eq_card_basis (t.basis b),Fintype.card_fin]
    suffices ∀ k (e : (ExtensionRows.select E (t.sample b)).length = k),
        (Coordinates.fromBasis ((t.basis b).reindex (finCongr e))).gens = List.ofFn (t.basis b) from
      this _ h
    rintro _ rfl
    simp [Coordinates.fromBasis,List.ofFn_eq_map]
  rw [he,t.ordered]

end Slice.Column

end Corners

end GI.LogSquared.Coordinates.Native
end
