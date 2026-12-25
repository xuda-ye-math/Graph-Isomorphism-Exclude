module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerRead

@[expose] public section

/-! # Realize canonical ordered bases by prime-field reduction and suffix tests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.FiniteAlgebra.ExtensionRows
namespace TowerReduction

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    (h : ScalarChart Γ b a c)

include h

variable [∀ i, DecidableEq (K i)]

theorem axesRead {xs : ∀ i, List (V i)}
    (hx : Word Γ (fun i => Elimination.rows (a i).tests (xs i))) :
    Word Γ (fun i => Elimination.rows (a i).tests (canonicalRows (xs i) (c i))) := by
  let l := fun i => (Coordinates.fromBasis (c i)).gens
  let m := fun i => (l i).length
  let R := fun i => reduceRows (xs i) (Coordinates.fromBasis (c i)).tests
  let v := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have w := Elimination.all_rows (p := p) (V := V) (xs := l)
    (cs := fun i => (a i).tests) h.space.width h.vectors
  have r := reduce (h.liftFin m) (xs := fun z => xs z.1) (v := v) (hx.liftFin m) w
  have q := Elimination.sub_row (p := fun z : Σ i, Fin (m i) => p z.1)
    (V := fun z => V z.1) (ds := fun z => (a z.1).tests)
    (x := v) (y := fun z => R z.1 (v z)) (h.space.field.prime.liftFin m) w r
  exact Elimination.map_rows (p := p) (V := V) (l := l) (cs := fun i => (a i).tests)
    (fun i x => x - R i x) (Elimination.count h.vectors) q

theorem canonical {xs : ∀ i, List (V i)}
    (hx : Word Γ (fun i => Elimination.rows (a i).tests (xs i))) :
    Word Γ (fun i => Elimination.rows (a i).tests (canonicalBasisRows (xs i) (c i))) :=
  (h.space.select (xs := fun i => canonicalRows (xs i) (c i)) (axesRead h hx)).congr
    fun i => congrArg (Elimination.rows (a i).tests) (choose_canonical (c i) (xs i)).symm

end TowerReduction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
