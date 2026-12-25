module

public import Isomorphism.LogSquared.LightRAM.RowReduce

@[expose] public section

/-! # Reconstruct the canonical basis from the complement projection -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.RAM.Formula GI.RAM.First.Image GI.RAM.Quartic
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {α : Type} {Γ : Formula.Context α}

open Elimination

namespace AlgebraRound

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K V : α → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (a : ∀ i, Basis (Fin (n i)) (K i) (V i))


variable (h : Nonunit.Visible Γ c) (hn : Num Γ n)
include h hn

set_option maxHeartbeats 650000 in
theorem canonical (l : ∀ i, List (V i))
    (hl : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (c i) (a i))).tests (l i))) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (c i) (a i))).tests
      (canonicalBasisRows (l i) (a i))) := by
  let ds := fun i => (Coordinates.fromBasis (tower (c i) (a i))).tests
  let xs := fun i => (Coordinates.fromBasis (a i)).gens
  let m := fun i => (xs i).length
  have size (i : α) : m i = n i := by simp [m,xs,Coordinates.fromBasis]
  have hm : Num Γ m := hn.congr fun i => (size i).symm
  let v := fun z : Σ i, Fin (m i) => (xs z.1).get z.2
  have hv : Word (Γ.bindFin m) (fun z => Elimination.row (ds z.1) (v z)) := by
    apply (TowerReduction.axis (fun z : Σ i, Fin (m i) => a z.1)
      (h.weaken (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩) (hn.liftFin m)
      (fun z => Fin.cast (size z.1) z.2) (Num.finIndex Γ m)).congr
    intro z
    dsimp only [v,xs]
    rw [List.get_eq_getElem]
    simp [Coordinates.fromBasis]
    rfl
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have red := reduce (Γ := Γ.bindFin m) (c := fun z => c z.1)
    (fun z => a z.1) (h.weaken inc) (hn.liftFin m) (fun z => l z.1) (hl.liftFin m) v hv
  apply BlockRun.orderedBasis a h hn (fun i => canonicalRows (l i) (a i))
  have sub := Elimination.sub_row (ds := fun z => ds z.1) (h.prime.liftFin m) hv red
  have w := Elimination.map_rows (p := p) (V := V) (cs := ds) (l := xs)
    (fun i x => x - GI.FiniteAlgebra.reduceRows (l i) (Coordinates.fromBasis (a i)).tests x)
    hm sub
  apply w.congr
  intro i
  apply congrArg (Elimination.rows (ds i))
  exact List.map_congr_left (fun _ _ => rfl)

end AlgebraRound

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
