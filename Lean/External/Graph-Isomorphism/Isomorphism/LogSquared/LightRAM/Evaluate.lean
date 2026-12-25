module

public import Isomorphism.LogSquared.LightRAM.ReadFrame

@[expose] public section

/-! # Evaluate a rectangular field matrix in the vector-major encoding -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula GI.RAM.Quartic GI.FiniteAlgebra Module ExtensionRows
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace FrameRows

variable {α : Type} {Γ : Formula.Context α} {p n m k : α → ℕ} [∀ i, Fact (p i).Prime]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Algebra (ZMod (p i)) (F i)]
    {e : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (F i)}
    (f : ∀ i, (Fin (n i) → F i) →ₗ[F i] (Fin (m i) → F i))

theorem space (h : Nonunit.Visible Γ e) (hm : Num Γ m) :
    ScalarSpace Γ e (fun i => tape (e i) (m i)) := by
  refine ⟨h,Nonunit.basis_width _ (hm.mul h.size),?_⟩
  intro β Δ a inc c v hc hv
  exact TowerReduction.smul (fun i => Pi.basisFun (F (a i)) (Fin (m (a i))))
    (h.weaken inc) (hm.weaken inc) c v hc hv

theorem map_basis {F : Type} [Field F] {k n m p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (T : (Fin n → F) →ₗ[F] (Fin m → F)) :
    (tape e n).gens.map (T.restrictScalars (ZMod p)) =
      expand e (List.ofFn fun i => T (Pi.basisFun F (Fin n) i)) := by
  change ((List.finRange (n*k)).map (tower e (Pi.basisFun F (Fin n)))).map _ = _
  rw [tower_rows]
  simp only [expand,Transport.expandRows,Coordinates.fromBasis,List.map_flatMap,
    List.flatMap_map,List.map_map,List.ofFn_eq_map,Function.comp_def,
    LinearMap.restrictScalars_apply,map_smul]

theorem evaluate (h : Nonunit.Visible Γ e) (hn : Num Γ n) (hm : Num Γ m)
    (cols : Word Γ (fun i => Elimination.rows (tape (e i) (m i)).tests
      (List.ofFn fun j => f i (Pi.basisFun (F i) (Fin (n i)) j))))
    (v : ∀ i, Fin (n i) → F i)
    (hv : Word Γ (fun i => Elimination.row (tape (e i) (n i)).tests (v i))) :
    Word Γ (fun i => Elimination.row (tape (e i) (m i)).tests (f i (v i))) := by
  let c := fun i => tower (e i) (Pi.basisFun (F i) (Fin (n i)))
  refine Operators.eval (fun i => tape (e i) (n i)) (fun i => (tape (e i) (m i)).tests)
    (fun i => (f i).restrictScalars (ZMod (p i))) v h.prime
    (space h hn).width (space h hm).width (Nonunit.basis_rows c h.prime (hn.mul h.size)) ?_ hv
  simp only [map_basis]
  exact (space h hm).expand cols

end FrameRows

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
