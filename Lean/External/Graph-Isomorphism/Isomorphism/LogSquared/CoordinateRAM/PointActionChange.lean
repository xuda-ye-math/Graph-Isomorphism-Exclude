module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionTensor

@[expose] public section

/-! # Use one table of basis coordinates for conversion in both directions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

open GI.FiniteAlgebra.ExtensionRows
variable {n : α → ℕ} {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))

variable {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (V i))

def Change (Γ : Formula.Context α) (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop :=
  let _ : ∀ i, Module (ZMod (p i)) (V i) :=
    fun i => Module.compHom _ (algebraMap (ZMod (p i)) (K i))
  let _ : ∀ i, IsScalarTower (ZMod (p i)) (K i) (V i) :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  Word Γ (fun i => rows (Coordinates.fromBasis (tower (b i) (d i))).tests
    (Coordinates.fromBasis (tower (b i) (c i))).gens)

theorem changeBoth (h : Nonunit.Visible Γ b) (hn : Num Γ n) (hm : Num Γ m)
    (ht : Change c d Γ b) (v : ∀ i, V i) :
    Word Γ (fun i => JobTape.restrictedRow (b i) (c i) (v i)) ↔
      Word Γ (fun i => JobTape.restrictedRow (b i) (d i) (v i)) := by
  let _ : ∀ i, Module (ZMod (p i)) (V i) :=
    fun i => Module.compHom _ (algebraMap (ZMod (p i)) (K i))
  let _ : ∀ i, IsScalarTower (ZMod (p i)) (K i) (V i) :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let a := fun i => Coordinates.fromBasis (tower (b i) (c i))
  let u := fun i => Coordinates.fromBasis (tower (b i) (d i))
  let f := fun i => LinearEquiv.refl (ZMod (p i)) (V i)
  have ha := Nonunit.basis_width (fun i => tower (b i) (c i)) (hn.mul h.size)
  have hu := Nonunit.basis_width (fun i => tower (b i) (d i)) (hm.mul h.size)
  have hx := Nonunit.basis_rows (fun i => tower (b i) (c i)) h.prime (hn.mul h.size)
  unfold Change at ht
  have tab : Word Γ (fun i => rows (u i).tests ((a i).gens.map (f i))) :=
    ht.congr fun i => by rw [show ⇑(f i) = id from rfl,List.map_id]
  constructor
  · exact GI.RAM.Quartic.Operators.eval a (fun i => (u i).tests)
      (fun i => (f i).toLinearMap) v h.prime ha hu hx tab
  · exact GI.RAM.Quartic.Operators.inverse a u f v h.prime ha hu hx tab

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
