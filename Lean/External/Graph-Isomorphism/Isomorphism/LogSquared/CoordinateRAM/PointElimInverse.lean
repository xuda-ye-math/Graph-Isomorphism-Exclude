module

public import Isomorphism.LogSquared.CoordinateRAM.PointElimOrbit

@[expose] public section

/-! # Recover the inverse shift by solving with its forward images on the tower basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
namespace BlockRun
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i))
open GI.RAM.Quartic.Elimination


def Forward (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (f : ∀ i, V i ≃ₗ[K i] V i) (Γ : Formula.Context α) : Prop :=
  let a := fun i => Coordinates.fromBasis (tower (b i) (c i))
  Word Γ (fun i => rows (a i).tests ((a i).gens.map (f i)))

theorem backward (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (f : ∀ i, V i ≃ₗ[K i] V i) (hf : Forward c b f Γ)
    (xs : ∀ i, List (V i))
    (hx : Word Γ (fun i => rows (Coordinates.fromBasis (tower (b i) (c i))).tests (xs i))) :
    Word Γ (fun i => rows (Coordinates.fromBasis (tower (b i) (c i))).tests
      ((xs i).map (f i).symm.toLinearMap)) := by
  let t := fun i => tower (b i) (c i)
  let a := fun i => Coordinates.fromBasis (t i)
  have hd := Nonunit.basis_width t (hn.mul h.size)
  have ht := Nonunit.basis_rows t h.prime (hn.mul h.size)
  let m := fun i => (xs i).length
  unfold Forward at hf
  have hr := all_rows (cs := fun i => (a i).tests) (xs := xs) hd hx
  apply map_rows (cs := fun i => (a i).tests) (l := xs) (fun i => ⇑(f i).symm.toLinearMap)
    (Elimination.count (cs := fun i => (a i).tests) (xs := xs) hx)
  let u := fun z : Σ i, Fin (m i) => a z.1
  exact GI.RAM.Quartic.Operators.inverse (Γ := Γ.bindFin m)
    u u (fun z => (f z.1).restrictScalars (ZMod (p z.1)))
    (fun z => (xs z.1).get z.2) (h.prime.liftFin m) (hd.liftFin m) (hd.liftFin m)
    (ht.liftFin m) (hf.liftFin m) hr

end BlockRun

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
