module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerAxes
public import GIMachine.Quartic.Affine.Scalars.Entry
public import GIMachine.Quartic.Elimination.Reduce

@[expose] public section

/-! # Compute extension-field reduction on a prime-field register tape -/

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

theorem encodeList {xs : ∀ i, List (V i)}
    (hx : Word Γ (fun i => Elimination.rows (a i).tests (xs i))) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i) (c i))).tests
      (xs i)) := by
  let m := fun i => (xs i).length
  have q := Elimination.all_rows (p := p) (V := V) (xs := xs) (cs := fun i => (a i).tests) h.space.width hx
  have w := (h.liftFin m).encode (v := fun z => (xs z.1).get z.2) q
  exact (Elimination.map_rows (p := p) (V := V) (l := xs)
    (cs := fun i => (Coordinates.fromBasis (tower (b i) (c i))).tests)
    (fun _ => id) (Elimination.count hx) w).congr fun i => by rw [List.map_id]

variable [∀ i, DecidableEq (K i)]

theorem reduce {xs : ∀ i, List (V i)} {v : ∀ i, V i}
    (hx : Word Γ (fun i => Elimination.rows (a i).tests (xs i)))
    (hv : Word Γ (fun i => Elimination.row (a i).tests (v i))) :
    Word Γ (fun i => Elimination.row (a i).tests
      (reduceRows (xs i) (Coordinates.fromBasis (c i)).tests (v i))) := by
  let t := fun i => tower (b i) (c i)
  have m := Nonunit.basis_width t (h.size.mul h.space.field.size)
  have w := encodeList h (h.space.expand hx)
  have d := Elimination.reduceRows (fun i => (Coordinates.fromBasis (t i)).tests)
    (fun i => expand (b i) (xs i)) v h.space.field.prime m w (h.encode hv)
  apply h.decode
  exact d.congr fun i => congrArg (Elimination.row (Coordinates.fromBasis (t i)).tests)
    (tower_reduce (b i) (c i) (xs i) (v i))

end TowerReduction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
