module

public import Isomorphism.LogSquared.CoordinateRAM.Sandwich

@[expose] public section

/-! # Elimination coordinates on the actual corner -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.Native.Corners
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

variable {E V : α → Type} [∀ i, Field (E i)] [∀ i, Algebra (ZMod (p i)) (E i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (E i) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (E i) (V i))} (h : Nonunit.Visible Γ b)
    (s : ∀ i, Slice (E i) (V i))
    (hs : Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests (s i).proj))

include h hs

theorem basisRows :
    Word Γ (fun i => rows (Coordinates.fromBasis (b i)).tests
      ((Coordinates.fromBasis ((s i).coords (Coordinates.fromBasis (b i))).elimBasis).gens.map
        ((s i).lift.restrictScalars (ZMod (p i))))) := by
  let d := fun i => Coordinates.fromBasis (b i)
  let c := fun i => (s i).coords (d i)
  have hw : Num Γ (fun i => (c i).tests.length) :=
    h.width.congr (fun _ => (List.length_map _).symm)
  have hg : Word Γ (fun i => rows (c i).tests (c i).gens) := by
    apply (products h (fun i => (s i).proj) hs).congr
    intro i
    simp only [rows,values,c,Slice.coords,List.map_map,Function.comp_def,LinearMap.comp_apply,
      LinearMap.restrictScalars_apply,Slice.lift_lower,d]
  apply (Elimination.echelon (fun i => (c i).tests) (fun i => (c i).gens) h.prime hw hg).congr
  intro i
  change rows (c i).tests _ = rows (d i).tests
    ((Coordinates.fromBasis (c i).elimBasis).gens.map _)
  simp only [rows,values,Coordinates.fromBasis,List.map_map,Function.comp_def,
    Coordinates.elimBasis_apply]
  conv_lhs =>
    rw [← List.map_get_finRange (GI.FiniteAlgebra.echelon (c i).gens (c i).tests)]
  simp only [List.map_map,Function.comp_def,values,c,Slice.coords,LinearMap.comp_apply]
  rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
end
