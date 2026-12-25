module

public import GIReduce.LogSquared.Coordinates.SliceColumn
public import GIReduce.Algebra.Finite.ExtensionRows

@[expose] public section

/-! # Read an ordered basis without choosing a vector on the input tape -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open Module GI.FiniteAlgebra
namespace Corners
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]


open ExtensionRows
theorem selectImage {W : Type} [AddCommGroup W] [Module E W] (T : V →ₗ[E] W)
    (hi : Function.Injective T) (xs : List V) :
    (select E xs).map T = select E (xs.map T) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h : T a ∈ rowSpan E (xs.map T) ↔ a ∈ rowSpan E xs := by
      rw [Coordinates.rowSpan_image]
      exact ⟨fun ⟨_,hx,he⟩ => hi he ▸ hx,fun hx => ⟨_,hx,rfl⟩⟩
    rw [List.map_cons,select_cons,select_cons,h]
    split <;> simp only [List.map_cons,ih]

namespace Slice.Column
variable {s : Slice E V} (t : s.Column)
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) E V]
    (b : Coordinates (ZMod p) (End E V))

def sample := b.gens.map fun x => x t.value

theorem spans : rowSpan E (t.sample b) = ⊤ := by
  let L : End E V →ₗ[E] V := LinearMap.applyₗ t.value
  change rowSpan E (b.gens.map L) = ⊤
  have hb : rowSpan E b.gens = ⊤ := by
    apply top_unique
    intro a _
    have ha : a ∈ rowSpan (ZMod p) b.gens := by rw [b.spans]; trivial
    exact (Submodule.span_le_restrictScalars (ZMod p) E _) ha
  rw [Coordinates.rowSpan_image,hb,Submodule.map_top,LinearMap.range_eq_top]
  exact fun x => ⟨t.encode x,t.eval x⟩

def basis : Basis (Fin (select E (t.sample b)).length) E V :=
  Basis.mk (select_spec _).1 (by rw [← rowSpan_range,(select_spec _).2,t.spans])

theorem ordered :
    (List.ofFn (t.basis b)).map t.encode = select E (b.gens.map (fun x => x * s.proj)) := by
  simp only [basis,Basis.coe_mk,List.ofFn_get]
  rw [selectImage _ t.injective,sample,List.map_map]
  simp only [Function.comp_def,t.first]

end Slice.Column

end Corners

end GI.LogSquared.Coordinates.Native
end
